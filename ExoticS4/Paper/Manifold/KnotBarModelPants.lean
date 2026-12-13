import ExoticS4.Paper.Manifold.KnotBarPantsIndexing
import ExoticS4.Paper.Manifold.ModelPantsSmooth
import ExoticS4.Paper.Manifold.ModelPantsEuler

/-! # Smooth pants surface for the C7 incidence

X 1489–1496 attaches one pants to each dual graph vertex and one annulus
to each dual edge. The two incident faces give a bijection of all pants
legs with the two cuff sides for every genus `27 + n` (X 1500–1504).
This constructs a smooth compact surface with the exact incidence. Its
embedding as the boundary of the planar-graph exterior is a further step.
-/

open Set Topology Function
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.Pants

/-- Distinct sides of a triangle give distinct cuffs (X 1493–1496). -/
theorem pants_injective {n : ℕ} (P : Face n) : Function.Injective (pants P) := by
  obtain ⟨ha, hb, hc, h₀, h₁, h₂⟩ := face_incidence P
  intro r s h
  have he := congrArg (fun q => s((edge q).1, (edge q).2)) h
  fin_cases r <;> fin_cases s <;> try rfl
  all_goals simp_all only [Sym2.eq_iff]
  all_goals aesop

/-- The second incident face uses the positive cuff half (X 1490–1496).
This convention fixes the transverse coordinate, and with it the leg direction. -/
def cuffSide {n : ℕ} (P : Face n) (r : Fin 3) : Bool :=
  decide (P = (incident (pants P r)).2)

private theorem face_eq_of_cuffSide {n : ℕ} (P : Face n) (r : Fin 3) :
    P = if cuffSide P r then (incident (pants P r)).2 else (incident (pants P r)).1 := by
  have h := (mem_incident P (pants P r)).mp ⟨r, rfl⟩
  by_cases hP : P = (incident (pants P r)).2
  · change P = if decide (P = (incident (pants P r)).2) then _ else _
    rw [ite_eq_left (by simpa using hP)]
    exact hP
  · change P = if decide (P = (incident (pants P r)).2) then _ else _
    rw [ite_eq_right (by simpa using hP)]
    exact h.resolve_right hP

/-- All legs of the C7 triangulation, paired with the two sides of each edge
(X 1490–1496). The first coordinate is exactly the given cuff incidence. -/
noncomputable def cuffSideEquiv (n : ℕ) : (Face n × Fin 3) ≃ (Edge n × Bool) :=
  Equiv.ofBijective (fun p => (pants p.1 p.2, cuffSide p.1 p.2)) (by
    constructor
    · intro p q h
      have he : pants p.1 p.2 = pants q.1 q.2 := congrArg Prod.fst h
      have hs : cuffSide p.1 p.2 = cuffSide q.1 q.2 := congrArg Prod.snd h
      have hp := face_eq_of_cuffSide p.1 p.2
      have hq := face_eq_of_cuffSide q.1 q.2
      rw [he, hs] at hp
      have hf : p.1 = q.1 := hp.trans hq.symm
      apply Prod.ext hf
      exact pants_injective q.1 (by simpa only [hf] using he)
    · rintro ⟨e, b⟩
      let P := if b then (incident e).2 else (incident e).1
      have hP : P = (incident e).1 ∨ P = (incident e).2 := by
        cases b <;> simp [P]
      obtain ⟨r, hr⟩ := (mem_incident P e).mpr hP
      refine ⟨(P, r), Prod.ext hr ?_⟩
      change decide (P = (incident (pants P r)).2) = b
      rw [hr]
      cases b <;> simp [P, incident_distinct])

/-- Conventional finite indices for the actual cuff-side bijection
(X 1489–1496). -/
noncomputable def indexedCuffSideEquiv (n : ℕ) :
    (Fin (2 * genus n - 2) × Fin 3) ≃ (Fin (3 * genus n - 3) × Bool) :=
  ((Equiv.prodCongr (faceEquiv n).symm (Equiv.refl _)).trans (cuffSideEquiv n)).trans
    (Equiv.prodCongr (edgeEquiv n) (Equiv.refl _))

/-- The first coordinate is the existing conventional pants incidence
(X 1493–1496). -/
@[simp] theorem indexedCuffSideEquiv_fst (n : ℕ)
    (P : Fin (2 * genus n - 2)) (r : Fin 3) :
    (indexedCuffSideEquiv n (P, r)).1 = indexedPants n P r := rfl

instance (n : ℕ) : NeZero (2 * genus n - 2) := ⟨by dsimp [genus]; omega⟩

/-- The compact smooth pants surface with C7 incidence in every genus
`27 + n` (X 1489–1504). No three-dimensional exterior is yet identified. -/
abbrev ModelSurface (n : ℕ) := ModelPants.MarkedSurface (indexedCuffSideEquiv n)

/-- The C7 model surface has the singular Euler characteristic of genus
`27 + n`, computed from its pants cover (X 1489–1504). -/
theorem euler_modelSurface (n : ℕ) :
    OAI.AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic ℚ (ModelSurface n)
      (2 - 2 * (genus n : ℤ)) := by
  have h := ModelPants.euler_markedSurface (indexedCuffSideEquiv n)
  convert h using 1; simp [genus, Nat.cast_sub (show 2 ≤ 2 * (27 + n) by omega)]

end ExoticS4.KnotBar.Pants
