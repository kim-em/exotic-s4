import ExoticS4.Lib.Gl2.OrbitGenus
import ExoticS4.Lib.Homological.GComplex
import ExoticS4.Paper.PlanarHom.VertexSplit

/-!
# Dotted-circle states of a ribbon-spine closure

The strand intervals and the port matchings define the circles in the vertex
closures for every tuple of end matchings (X 4033–4053).
-/

namespace ExoticS4.PlanarHom.Spine

open Gl2

variable {E : Type} (S : Spine E)

/-- The permutation joining the two feet of each strand interval. -/
def strandPerm : Equiv.Perm S.PFoot :=
  Function.Involutive.toPerm S.ι S.ι_ι

/-- The permutation joining feet paired by the end matchings at the ports. -/
def closurePerm (b : S.Bars) (hb : ∀ e, b e ≠ []) : Equiv.Perm S.PFoot :=
  Function.Involutive.toPerm (S.endMap b) (S.endMap_endMap hb)

/-- The circles of the matching closure over all vertices of the cut. -/
abbrev ClosureCircles (b : S.Bars) (hb : ∀ e, b e ≠ []) :=
  PairOrbit S.strandPerm (S.closurePerm b hb)

/-- Two feet are joined by strand intervals and port arcs if and only if
they index the same matching-closure circle (X 4033–4039). -/
theorem circ_iff_pairOrbit {b : S.Bars} (hb : ∀ e, b e ≠ []) (x y : S.PFoot) :
    S.Circ b x y ↔
      pairOrbit S.strandPerm (S.closurePerm b hb) x =
        pairOrbit S.strandPerm (S.closurePerm b hb) y := by
  let ρ := S.strandPerm
  let τ := S.closurePerm b hb
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ step ih =>
      rcases step with rfl | rfl
      · exact ih.trans (pairOrbit_apply_of_mem ρ τ (left_mem_closure ρ τ) _).symm
      · exact ih.trans (pairOrbit_apply_of_mem ρ τ (right_mem_closure ρ τ) _).symm
  · intro h
    obtain ⟨g, hg, rfl⟩ := (pairOrbit_eq_iff ρ τ).1 h.symm
    clear h
    have paths : ∀ z, S.Circ b z (g z) ∧ S.Circ b (g z) z := by
      induction hg using Subgroup.closure_induction with
      | mem a ha =>
        rcases Set.mem_insert_iff.1 ha with rfl | ha
        · exact fun z => ⟨.single (Or.inl rfl), .single (Or.inl (S.ι_ι z).symm)⟩
        · obtain rfl := Set.mem_singleton_iff.1 ha
          exact fun z => ⟨.single (Or.inr rfl), .single (Or.inr (S.endMap_endMap hb z).symm)⟩
      | one => exact fun _ => ⟨.refl, .refl⟩
      | mul a d _ _ iha ihd =>
        exact fun z => ⟨(ihd z).1.trans (iha (d z)).1, (iha (d z)).2.trans (ihd z).2⟩
      | inv a _ iha => exact fun z => by simpa using (iha (a⁻¹ z)).symm
    exact (paths x).1

section Grading

variable [Finite E] {b : S.Bars} (hb : ∀ e, b e ≠ [])

/-- The quantum degree of an unlink state before the edge bending shifts
(X 4049–4053). A single circle contributes `−1` undotted and `1` dotted. -/
noncomputable def closureDegree (dots : S.ClosureCircles b hb → Bool) : ℤ :=
  letI := Fintype.ofFinite (S.ClosureCircles b hb)
  letI := Fintype.ofFinite {c // dots c = true}
  2 * (Fintype.card {c // dots c = true} : ℤ) - Fintype.card (S.ClosureCircles b hb)

/-- The bigraded space of the matching-closure coefficient. The shift is
the sum of the quantum corrections for the bent cuts (X 4039–4053). -/
noncomputable def closureCoefficient (k : Type) [CommRing k] (shift : ℤ) : GComplex k :=
  GComplex.sum (S.ClosureCircles b hb → Bool) fun dots =>
    (GComplex.unit k).qshift (shift + S.closureDegree hb dots)

/-- The basis vector with the specified `1, X` labels on the closure circles
(X 4039–4053). -/
noncomputable def closureState (k : Type) [CommRing k] (shift : ℤ)
    (dots : S.ClosureCircles b hb → Bool) : (S.closureCoefficient hb k shift).V :=
  GComplex.sumIncl (fun labels => (GComplex.unit k).qshift (shift + S.closureDegree hb labels))
    dots (1 : k)

/-- The matching-closure basis has homological degree zero and the sum of
the circle quantum degrees with the bending correction (X 4049–4053). -/
theorem closureState_mem_degree (k : Type) [CommRing k] (shift : ℤ)
    (dots : S.ClosureCircles b hb → Bool) :
    S.closureState hb k shift dots ∈
      (S.closureCoefficient hb k shift).deg 0 (shift + S.closureDegree hb dots) :=
  GComplex.sumIncl_mem _ dots (by
    let q := shift + S.closureDegree hb dots
    change (1 : k) ∈ (if (0 : ℤ) = 0 ∧ q - q = 0 then ⊤ else ⊥ : Submodule k k)
    simp)

end Grading

/-- The interval data of `Spine` alone do not imply the existence of the
vertex incidence required by X 4018–4022 and 4093–4095. -/
theorem exists_spine_without_vertex_incidence :
    ∃ S : Spine Bool, ∀ (V : Type) (vertex : Bool × Bool → V),
      (∀ x : S.PFoot, vertex (S.ι x).1 = vertex x.1) →
      vertex (true, false) = vertex (true, true) := by
  let S : Spine Bool :=
    { k := fun _ => 2
      ι := fun ⟨(e, s), i⟩ => ⟨(!e, if i = 0 then s else !s), i⟩
      ι_ι := by
        rintro ⟨⟨e, s⟩, i⟩
        by_cases hi : i = 0 <;> simp [hi]
      ι_edge := by
        rintro ⟨⟨e, s⟩, i⟩
        cases e <;> simp }
  exact ⟨S, fun V vertex h => (h ⟨(false, false), 0⟩).trans (h ⟨(false, false), 1⟩).symm⟩

end ExoticS4.PlanarHom.Spine
