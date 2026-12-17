import Target

/-
Adapted under Apache-2.0 from D5/S3/Combinatorics/Graph/ZeroDivisor/AlvirConjectureEleven.lean
at f756fd7a6fd9869b09ad875b9114a42b6a8d663d.
This version uses the frozen definitions and explicit universe and type binders.
-/

universe u v

open D5.S3.Combinatorics.Graph.ZeroDivisor.Support (Vertex graph)
open D5.S3.Combinatorics.Graph.ZeroDivisor.AlvirConjectureEleven
  (zeroDivisors annihilator annihilatorSetoid Classes compressedGraph)

private def smallClaim : Prop := wishpool_target_prop.{0,0}

private theorem prod_mul_zero_iff {K : Type u} {L : Type v} [Field K] [Field L] (x y : K × L) :
    x * y = 0 ↔ (x.1 = 0 ∨ y.1 = 0) ∧ (x.2 = 0 ∨ y.2 = 0) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change (a * c, b * d) = (0, 0) ↔ _
  simp only [Prod.mk.injEq, mul_eq_zero]

private theorem mem_zeroDivisors_prod {K : Type u} {L : Type v} [Field K] [Field L] (x : K × L) :
    x ∈ zeroDivisors (K × L) ↔ x.1 = 0 ∨ x.2 = 0 := by
  change (∃ y : K × L, y ≠ 0 ∧ x * y = 0) ↔ _
  constructor
  · rintro ⟨y, hy, hxy⟩
    by_contra h
    push Not at h
    obtain ⟨h₁, h₂⟩ := (prod_mul_zero_iff x y).mp hxy
    exact hy (Prod.ext (h₁.resolve_left h.1) (h₂.resolve_left h.2))
  · rintro (h | h)
    · exact ⟨(1, 0), by simp, (prod_mul_zero_iff _ _).mpr ⟨Or.inl h, Or.inr rfl⟩⟩
    · exact ⟨(0, 1), by simp, (prod_mul_zero_iff _ _).mpr ⟨Or.inr rfl, Or.inl h⟩⟩

private theorem vertex_sides {K : Type u} {L : Type v} [Field K] [Field L] (x : Vertex (K × L)) :
    (x.val.1 = 0 ∧ x.val.2 ≠ 0) ∨ (x.val.1 ≠ 0 ∧ x.val.2 = 0) := by
  rcases (mem_zeroDivisors_prod x.val).mp x.property.2 with h | h
  · exact Or.inl ⟨h, fun h' => x.property.1 (Prod.ext h h')⟩
  · exact Or.inr ⟨fun h' => x.property.1 (Prod.ext h' h), h⟩

private noncomputable def side {K : Type u} {L : Type v} [Field K] [Field L]
    (x : Vertex (K × L)) : Bool := by
  classical
  exact if x.val.1 = 0 then false else true

private theorem mul_zero_iff_sides_ne {K : Type u} {L : Type v} [Field K] [Field L]
    (x y : Vertex (K × L)) : x.val * y.val = 0 ↔ side x ≠ side y := by
  rw [prod_mul_zero_iff]
  rcases vertex_sides x with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩ <;>
    rcases vertex_sides y with ⟨hy₁, hy₂⟩ | ⟨hy₁, hy₂⟩ <;>
    simp [side, hx₁, hx₂, hy₁, hy₂]

private theorem annihilator_eq_iff_sides_eq {K : Type u} {L : Type v} [Field K] [Field L]
    (x y : Vertex (K × L)) : annihilator x.val = annihilator y.val ↔ side x = side y := by
  constructor
  · intro heq
    have h : x.val.1 = 0 ↔ y.val.1 = 0 := by
      have hmem : (1, 0) ∈ annihilator x.val ↔ (1, 0) ∈ annihilator y.val := by
        rw [heq]
      simpa [annihilator, prod_mul_zero_iff] using hmem
    by_cases hx : x.val.1 = 0
    · simp [side, hx, h.mp hx]
    · simp [side, hx, mt h.mpr hx]
  · intro heq
    ext z
    change x.val * z = 0 ↔ y.val * z = 0
    rw [prod_mul_zero_iff, prod_mul_zero_iff]
    rcases vertex_sides x with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩ <;>
      rcases vertex_sides y with ⟨hy₁, hy₂⟩ | ⟨hy₁, hy₂⟩ <;>
      simp_all [side]

private def axisVertex {K : Type u} {L : Type v} [Field K] [Field L] : Bool → Vertex (K × L)
  | false => ⟨(0, 1), by simp,
      (mem_zeroDivisors_prod _).mpr (Or.inl rfl)⟩
  | true => ⟨(1, 0), by simp,
      (mem_zeroDivisors_prod _).mpr (Or.inr rfl)⟩

private theorem side_axisVertex {K : Type u} {L : Type v} [Field K] [Field L] (b : Bool) :
    side (axisVertex (K := K) (L := L) b) = b := by
  cases b <;> simp [side, axisVertex]

private noncomputable def classSide {K : Type u} {L : Type v} [Field K] [Field L] :
    Classes (K × L) ≃ Bool where
  toFun q := Quotient.liftOn q side (fun x y h => (annihilator_eq_iff_sides_eq x y).mp h)
  invFun b := Quotient.mk _ (axisVertex b)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ x =>
      apply Quotient.sound
      exact (annihilator_eq_iff_sides_eq _ x).mpr (side_axisVertex (side x))
  right_inv := side_axisVertex

/-- Each product of two fields has one compressed edge, joining the two axes. -/
private noncomputable def compressedIsoEdge {K : Type u} {L : Type v} [Field K] [Field L] :
    compressedGraph (K × L) ≃g SimpleGraph.completeGraph Bool where
  toEquiv := classSide
  map_rel_iff' := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        change side x ≠ side y ↔
          (Quotient.mk (annihilatorSetoid (K × L)) x ≠ Quotient.mk _ y ∧ x.val * y.val = 0)
        rw [mul_zero_iff_sides_ne]
        exact ⟨fun h => ⟨fun hq => h ((annihilator_eq_iff_sides_eq x y).mp
          (Quotient.exact hq)), h⟩, And.right⟩

private theorem vertexCard {K : Type u} {L : Type v} [Field K] [Field L] :
    Cardinal.mk (Vertex (K × L)) =
      Cardinal.mk {x : K × L // x ≠ 0 ∧ (x.1 = 0 ∨ x.2 = 0)} :=
  Cardinal.mk_congr (Equiv.subtypeEquivProp (funext fun x => propext (
    and_congr_right fun _ => mem_zeroDivisors_prod x)))

private theorem complementCard {K : Type u} {L : Type v} [Field K] [Field L] :
    Cardinal.mk ((zeroDivisors (K × L))ᶜ : Set (K × L)) =
      Cardinal.mk {x : K × L // ¬(x.1 = 0 ∨ x.2 = 0)} :=
  Cardinal.mk_congr (Equiv.subtypeEquivProp (funext fun x => propext (not_congr (mem_zeroDivisors_prod x))))

private local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private abbrev FirstRing := ZMod 3 × ZMod 7
private abbrev SecondRing := ZMod 2 × ZMod 13

private theorem firstVertexCard : Cardinal.mk (Vertex (FirstRing)) = (↑(8 : ℕ) : Cardinal) := by
  rw [vertexCard, Cardinal.mk_fintype]
  apply congrArg (fun n : ℕ => (n : Cardinal))
  decide

private theorem secondVertexCard : Cardinal.mk (Vertex (SecondRing)) = (↑(13 : ℕ) : Cardinal) := by
  rw [vertexCard, Cardinal.mk_fintype]
  apply congrArg (fun n : ℕ => (n : Cardinal))
  decide

private theorem firstComplementCard :
    Cardinal.mk ((zeroDivisors (FirstRing))ᶜ : Set (FirstRing)) = (↑(12 : ℕ) : Cardinal) := by
  rw [complementCard, Cardinal.mk_fintype]
  apply congrArg (fun n : ℕ => (n : Cardinal))
  decide

private theorem secondComplementCard :
    Cardinal.mk ((zeroDivisors (SecondRing))ᶜ : Set (SecondRing)) = (↑(12 : ℕ) : Cardinal) := by
  rw [complementCard, Cardinal.mk_fintype]
  apply congrArg (fun n : ℕ => (n : Cardinal))
  decide

/-- The products of fields of sizes 3 and 7, and 2 and 13, refute the reverse implication. -/
private theorem smallResult : ¬ smallClaim := by
  intro h
  have hr := h FirstRing SecondRing
  obtain ⟨e⟩ := hr.mpr ⟨⟨RelIso.trans compressedIsoEdge (RelIso.symm compressedIsoEdge)⟩, by
    simp only [firstComplementCard, secondComplementCard, Cardinal.lift_natCast]⟩
  have hc := Cardinal.lift_mk_eq'.mpr ⟨e.toEquiv⟩
  simp only [firstVertexCard, secondVertexCard, Cardinal.lift_natCast] at hc
  norm_num at hc

private theorem map_mul_zero_iff {R : Type u} {T : Type v} [CommRing R] [CommRing T]
    (e : R ≃+* T) (x y : R) : e x * e y = 0 ↔ x * y = 0 := by
  rw [← map_mul, ← e.map_zero]
  exact e.injective.eq_iff

private theorem mem_zeroDivisors_map_iff {R : Type u} {T : Type v} [CommRing R] [CommRing T]
    (e : R ≃+* T) (x : R) : x ∈ zeroDivisors R ↔ e x ∈ zeroDivisors T := by
  change (∃ y : R, y ≠ 0 ∧ x * y = 0) ↔ ∃ z : T, z ≠ 0 ∧ e x * z = 0
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨e y, fun h => hy (e.injective (h.trans e.map_zero.symm)),
      (map_mul_zero_iff e x y).mpr hxy⟩
  · rintro ⟨z, hz, hxz⟩
    obtain ⟨y, rfl⟩ := e.surjective z
    exact ⟨y, fun h => hz (h ▸ e.map_zero), (map_mul_zero_iff e x y).mp hxz⟩

private def vertexEquiv {R : Type u} {T : Type v} [CommRing R] [CommRing T]
    (e : R ≃+* T) : Vertex R ≃ Vertex T :=
  e.toEquiv.subtypeEquiv fun x =>
    and_congr (not_congr (show x = 0 ↔ e x = 0 by rw [← e.map_zero, e.injective.eq_iff]))
      (mem_zeroDivisors_map_iff e x)

private def graphIso {R : Type u} {T : Type v} [CommRing R] [CommRing T]
    (e : R ≃+* T) : graph R ≃g graph T where
  toEquiv := vertexEquiv e
  map_rel_iff' := by
    intro x y
    exact and_congr (vertexEquiv e).injective.ne_iff (map_mul_zero_iff e x.val y.val)

private theorem annihilator_eq_map_iff {R : Type u} {T : Type v} [CommRing R] [CommRing T]
    (e : R ≃+* T) (x y : Vertex R) :
    annihilator x.val = annihilator y.val ↔
      annihilator (vertexEquiv e x).val = annihilator (vertexEquiv e y).val := by
  constructor
  · intro h
    ext z
    obtain ⟨w, rfl⟩ := e.surjective z
    change e x.val * e w = 0 ↔ e y.val * e w = 0
    rw [map_mul_zero_iff, map_mul_zero_iff]
    change w ∈ annihilator x.val ↔ w ∈ annihilator y.val
    rw [h]
  · intro h
    ext w
    change x.val * w = 0 ↔ y.val * w = 0
    rw [← map_mul_zero_iff e x.val w, ← map_mul_zero_iff e y.val w]
    change e w ∈ annihilator (vertexEquiv e x).val ↔
      e w ∈ annihilator (vertexEquiv e y).val
    rw [h]

private def classEquiv {R : Type u} {T : Type v} [CommRing R] [CommRing T]
    (e : R ≃+* T) : Classes R ≃ Classes T :=
  Quotient.congr (vertexEquiv e) (annihilator_eq_map_iff e)

private def compressedIso {R : Type u} {T : Type v} [CommRing R] [CommRing T]
    (e : R ≃+* T) : compressedGraph R ≃g compressedGraph T where
  toEquiv := classEquiv e
  map_rel_iff' := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        exact and_congr (classEquiv e).injective.ne_iff (map_mul_zero_iff e x.val y.val)

private def complementEquiv {R : Type u} {T : Type v} [CommRing R] [CommRing T]
    (e : R ≃+* T) : ((zeroDivisors R)ᶜ : Set R) ≃ ((zeroDivisors T)ᶜ : Set T) :=
  e.toEquiv.subtypeEquiv fun x => not_congr (mem_zeroDivisors_map_iff e x)

private theorem claim_imp_smallClaim (h : wishpool_target_prop.{u,v}) : smallClaim := by
  intro R S _ _
  let e : R ≃+* ULift.{u} R := ULift.ringEquiv.symm
  let f : S ≃+* ULift.{v} S := ULift.ringEquiv.symm
  have ordinary :
      Nonempty (graph R ≃g graph S) ↔ Nonempty (graph (ULift.{u} R) ≃g graph (ULift.{v} S)) :=
    ⟨fun ⟨g⟩ => ⟨(graphIso e).symm.trans (g.trans (graphIso f))⟩,
      fun ⟨g⟩ => ⟨(graphIso e).trans (g.trans (graphIso f).symm)⟩⟩
  have compressed : Nonempty (compressedGraph R ≃g compressedGraph S) ↔
      Nonempty (compressedGraph (ULift.{u} R) ≃g compressedGraph (ULift.{v} S)) :=
    ⟨fun ⟨g⟩ => ⟨(compressedIso e).symm.trans (g.trans (compressedIso f))⟩,
      fun ⟨g⟩ => ⟨(compressedIso e).trans (g.trans (compressedIso f).symm)⟩⟩
  have complements :
      Cardinal.lift.{0} (Cardinal.mk ((zeroDivisors R)ᶜ : Set R)) =
        Cardinal.lift.{0} (Cardinal.mk ((zeroDivisors S)ᶜ : Set S)) ↔
      Cardinal.lift.{v} (Cardinal.mk ((zeroDivisors (ULift.{u} R))ᶜ : Set (ULift.{u} R))) =
        Cardinal.lift.{u} (Cardinal.mk ((zeroDivisors (ULift.{v} S))ᶜ : Set (ULift.{v} S))) := by
    rw [Cardinal.lift_mk_eq', Cardinal.lift_mk_eq']
    exact ⟨fun ⟨g⟩ => ⟨(complementEquiv e).symm.trans (g.trans (complementEquiv f))⟩,
      fun ⟨g⟩ => ⟨(complementEquiv e).trans (g.trans (complementEquiv f).symm)⟩⟩
  exact ordinary.trans ((h (ULift.{u} R) (ULift.{v} S)).trans
    (and_congr compressed complements).symm)

/-- The Type 0 counterexample refutes the conjecture in every pair of carrier universes. -/
theorem wishpool_disproof : ¬ wishpool_target_prop.{u,v} :=
  smallResult ∘ claim_imp_smallClaim
