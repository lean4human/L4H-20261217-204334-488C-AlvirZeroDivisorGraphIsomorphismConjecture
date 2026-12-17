import Mathlib

universe u v

/-- An actual nonzero zero-divisor, with a nonzero annihilating witness. -/
abbrev D5.S3.Combinatorics.Graph.ZeroDivisor.Support.Vertex (R : Type u) [CommRing R] :=
  {x : R // x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ x * y = 0}

/-- Two distinct actual zero-divisors are adjacent exactly when their product vanishes. -/
def D5.S3.Combinatorics.Graph.ZeroDivisor.Support.graph (R : Type u) [CommRing R] :
    SimpleGraph (D5.S3.Combinatorics.Graph.ZeroDivisor.Support.Vertex R) where
  Adj x y := x ≠ y ∧ x.val * y.val = 0
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, by simpa only [mul_comm] using h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- The full zero-divisor set used in the cardinality condition. -/
def D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.zeroDivisors
    (R : Type u) [CommRing R] : Set R :=
  {x | ∃ y : R, y ≠ 0 ∧ x * y = 0}

def D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.annihilator
    {R : Type u} [CommRing R] (x : R) : Set R :=
  {y | x * y = 0}

def D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.annihilatorSetoid
    (R : Type u) [CommRing R] :
    Setoid (D5.S3.Combinatorics.Graph.ZeroDivisor.Support.Vertex R) where
  r x y :=
    D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.annihilator x.val =
      D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.annihilator y.val
  iseqv := ⟨fun x => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- The vertices of the compressed graph are classes under equality of annihilators. -/
def D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.Classes
    (R : Type u) [CommRing R] :=
  Quotient (D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.annihilatorSetoid R)

theorem D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.mul_zero_congr
    {R : Type u} [CommRing R]
    {x x' y y' : D5.S3.Combinatorics.Graph.ZeroDivisor.Support.Vertex R}
    (hx : D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.annihilator x.val =
      D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.annihilator x'.val)
    (hy : D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.annihilator y.val =
      D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.annihilator y'.val) :
    (x.val * y.val = 0) = (x'.val * y'.val = 0) := by
  calc
    (x.val * y.val = 0) = (x'.val * y.val = 0) :=
      congrArg (fun s : Set R => y.val ∈ s) hx
    (x'.val * y.val = 0) = (y.val * x'.val = 0) := by rw [mul_comm]
    (y.val * x'.val = 0) = (y'.val * x'.val = 0) :=
      congrArg (fun s : Set R => x'.val ∈ s) hy
    (y'.val * x'.val = 0) = (x'.val * y'.val = 0) := by rw [mul_comm]

def D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.classMulZero
    {R : Type u} [CommRing R]
    (a b : D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.Classes R) : Prop :=
  Quotient.liftOn₂ a b (fun x y => x.val * y.val = 0)
    (fun x x' y y' hx hy =>
      D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.mul_zero_congr hx hy)

/-- Two distinct classes are adjacent exactly when their representatives multiply to zero. -/
def D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.compressedGraph
    (R : Type u) [CommRing R] :
    SimpleGraph (D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.Classes R) where
  Adj a b := a ≠ b ∧
    D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.classMulZero a b
  symm := ⟨by
    intro a b h
    constructor
    · exact h.1.symm
    · induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      simpa only [D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.classMulZero,
        Quotient.liftOn₂_mk, mul_comm] using h.2⟩
  loopless := ⟨fun a h => h.1 rfl⟩

/-- Alvir's Conjecture 11 for arbitrary commutative rings. -/
def wishpool_target_prop : Prop :=
  ∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S],
    Nonempty (D5.S3.Combinatorics.Graph.ZeroDivisor.Support.graph R ≃g
      D5.S3.Combinatorics.Graph.ZeroDivisor.Support.graph S) ↔
      Nonempty (D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.compressedGraph R ≃g
        D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.compressedGraph S) ∧
        Cardinal.lift.{v} (Cardinal.mk
          ((D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.zeroDivisors R)ᶜ : Set R)) =
        Cardinal.lift.{u} (Cardinal.mk
          ((D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven.zeroDivisors S)ᶜ : Set S))
