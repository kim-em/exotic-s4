module

public import ExoticS4.Lib.Homological.DeformationRetract
public import ExoticS4.Spikes.FullBoundaryPants

/-!
# The relative cellular complex of the three cuffs

Use the oriented cuff and pants differentials of X 5591–5614. Their actual
mapping cone retracts to the simultaneous holonomy difference, in degrees
zero and one. The construction uses the tested coefficient module throughout.
Comparing this cellular model with a geometric associated layer is a separate input.
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.ThreeCuff

set_option backward.isDefEq.respectTransparency false

open GComplex Spikes.FullBoundaryPants

variable {R : Type} [CommRing R]
variable {U V : Type} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]

/-- A map of coefficient modules, both placed in bidegree zero. -/
def coefficientMap (f : U →ₗ[R] V) : Hom (ofModule (k := R) U) (ofModule V) where
  f := f
  comm := LinearMap.ext fun _ => map_zero f
  deg_le h q x hx := by
    by_cases hq : h = 0 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := hq
      exact mem_ofModule_deg_zero _ _
    · rw [eq_zero_of_mem_ofModule_deg U hq hx]
      exact zero_mem _

/-- Two modules in degrees zero and one with differential `f`. -/
abbrev twoTerm (f : U →ₗ[R] V) : GComplex R := (cone (coefficientMap (-f))).unshift

theorem twoTerm_d (f : U →ₗ[R] V) (x : U) (y : V) :
    (twoTerm f).d (x, y) = (0, f x) := by
  change -((cone (coefficientMap (-f))).d (x, y)) = _
  rw [cone_d_apply (coefficientMap (-f))]
  change (-(-(0 : U)), -((-f) x + 0)) = _
  simp

theorem twoTerm_deg (f : U →ₗ[R] V) (h q : ℤ) (x : U) (y : V) :
    (x, y) ∈ (twoTerm f).deg h q ↔
      (¬(h = 0 ∧ q = 0) → x = 0) ∧ (¬(h = 1 ∧ q = 0) → y = 0) := by
  change (x ∈ (ofModule (k := R) U).deg (h - 1 + 1) q ∧
    y ∈ (ofModule (k := R) V).deg (h - 1) q) ↔ _
  by_cases h0 : h = 0 ∧ q = 0 <;> by_cases h1 : h = 1 ∧ q = 0 <;>
    simp [ofModule, sub_eq_zero, h0, h1]

/-- The oriented edges and vertices before the boundary term is suspended
into the cellular cone, in degrees one and two. -/
abbrev graph (f : U →ₗ[R] V) : GComplex R := (twoTerm (-f)).unshift

theorem graph_d (f : U →ₗ[R] V) (x : U) (y : V) :
    (graph f).d (x, y) = (0, f x) := by
  change -((twoTerm (-f)).d (x, y)) = _
  rw [twoTerm_d]
  change (-(0 : U), -((-f) x)) = _
  simp

theorem graph_deg (f : U →ₗ[R] V) (h q : ℤ) (x : U) (y : V) :
    (x, y) ∈ (graph f).deg h q ↔
      (¬(h = 1 ∧ q = 0) → x = 0) ∧ (¬(h = 2 ∧ q = 0) → y = 0) := by
  change (x, y) ∈ (twoTerm (-f)).deg (h - 1) q ↔ _
  rw [twoTerm_deg]
  have e : h - 1 = 1 ↔ h = 2 := by omega
  rw [sub_eq_zero, e]

variable (A B : V →ₗ[R] V)

local notation "Edges" => V × V
local notation "Cuffs" => V × V × V

/-- Boundary on the three oriented cuffs in the transported third coordinate. -/
def cuffFaces : Cuffs →ₗ[R] Cuffs where
  toFun x := cuffBoundary A B x.1 x.2.1 x.2.2
  map_add' x y := by ext <;> simp [cuffBoundary] <;> abel
  map_smul' c x := by ext <;> simp [cuffBoundary, smul_sub]

/-- Boundary on the pants rose. -/
def pantsFaces : Edges →ₗ[R] V :=
  ((A - LinearMap.id).coprod (B - LinearMap.id))

/-- The edge part of the oriented inclusion. -/
def edgeInclusion : Cuffs →ₗ[R] Edges where
  toFun x := cuffToPants A x.1 x.2.1 x.2.2
  map_add' x y := by ext <;> simp [cuffToPants] <;> abel
  map_smul' c x := by ext <;> simp [cuffToPants, smul_sub]

/-- The three cuff vertices meet the same pants vertex. -/
def vertexFold : Cuffs →ₗ[R] V where
  toFun x := x.1 + x.2.1 + x.2.2
  map_add' x y := by dsimp; abel
  map_smul' c x := by simp [smul_add]

/-- The chain map including the three cuff circles in the pants rose. -/
def inclusion : Hom (graph (cuffFaces A B)) (graph (pantsFaces A B)) where
  f := (edgeInclusion A).prodMap (vertexFold (R := R))
  comm := by
    apply LinearMap.ext
    rintro ⟨⟨x, y, z⟩, w⟩
    simp only [LinearMap.comp_apply, graph_d]
    erw [graph_d (pantsFaces A B)]
    exact Prod.ext (map_zero (edgeInclusion A)) (cuffToPants_boundary A B x y z).symm
  deg_le h q x hx := by
    obtain ⟨e, v⟩ := x
    obtain ⟨he, hv⟩ := (graph_deg _ _ _ _ _).mp hx
    apply (graph_deg (pantsFaces A B) h q _ _).mpr
    exact ⟨fun hn => (congrArg (edgeInclusion A) (he hn)).trans (map_zero _),
      fun hn => (congrArg (vertexFold (R := R)) (hv hn)).trans (map_zero _)⟩

/-- The actual mapping cone, with the three cuff edges in degree zero. -/
abbrev complex := cone (inclusion A B)

/-- The simultaneous difference on the two pants generators. -/
def difference : V →ₗ[R] Edges := (A - LinearMap.id).prod (B - LinearMap.id)

theorem complex_d (x p : Cuffs) (e : Edges) (t : V) :
    (complex A B).d ((x, p), (e, t)) =
      ((0, -cuffFaces A B x), (edgeInclusion A x, vertexFold (R := R) p + pantsFaces A B e)) := by
  rw [cone_d_apply (inclusion A B), graph_d (cuffFaces A B), graph_d (pantsFaces A B)]
  change ((-(0 : Cuffs), -cuffFaces A B x),
    (edgeInclusion A x + 0, vertexFold (R := R) p + pantsFaces A B e)) = _
  simp

theorem complex_deg (h q : ℤ) (x p : Cuffs) (e : Edges) (t : V) :
    ((x, p), (e, t)) ∈ (complex A B).deg h q ↔
      (¬(h = 0 ∧ q = 0) → x = 0) ∧ (¬(h = 1 ∧ q = 0) → p = 0) ∧
      (¬(h = 1 ∧ q = 0) → e = 0) ∧ (¬(h = 2 ∧ q = 0) → t = 0) := by
  rw [mem_cone_deg (inclusion A B), graph_deg, graph_deg]
  have h0 : h + 1 = 1 ↔ h = 0 := by omega
  have h1 : h + 1 = 2 ↔ h = 1 := by omega
  rw [h0, h1, and_assoc]

/-- Recover the two residual differences from the cuff vertices and the
two pants edges. -/
def residual : Cuffs × Edges →ₗ[R] Edges :=
  let e := (LinearMap.fst R V V).comp (LinearMap.snd R Cuffs Edges)
  let f := (LinearMap.snd R V V).comp (LinearMap.snd R Cuffs Edges)
  let p := (LinearMap.fst R V (V × V)).comp (LinearMap.fst R Cuffs Edges)
  let q := (LinearMap.fst R V V).comp
    ((LinearMap.snd R V (V × V)).comp (LinearMap.fst R Cuffs Edges))
  let u := -p - (A - LinearMap.id).comp e
  u.prod (-q - (B - LinearMap.id).comp f - (B - LinearMap.id).comp u)

/-- The cuff vertex coordinates that include the reduced degree-one module. -/
def vertexSection : Edges →ₗ[R] Cuffs :=
  let u := LinearMap.fst R V V
  let v := LinearMap.snd R V V
  let bu := (B - LinearMap.id).comp u
  (-u).prod ((-v - bu).prod (u + v + bu))

/-- The projection from the cone to the complex of simultaneous differences. -/
def projection : Hom (complex A B) (twoTerm (difference A B)) where
  f := {
    toFun := fun g => (g.1.1.2.2, residual A B (g.1.2, g.2.1))
    map_add' := fun g g' => Prod.ext rfl (map_add (residual A B) (g.1.2, g.2.1) (g'.1.2, g'.2.1))
    map_smul' := fun c g => Prod.ext rfl (map_smul (residual A B) c (g.1.2, g.2.1)) }
  comm := by
    apply LinearMap.ext
    rintro ⟨⟨⟨x, y, z⟩, p⟩, e, t⟩
    change (((complex A B).d (((x, y, z), p), (e, t))).1.1.2.2,
      residual A B (((complex A B).d (((x, y, z), p), (e, t))).1.2,
        ((complex A B).d (((x, y, z), p), (e, t))).2.1)) =
      (twoTerm (difference A B)).d (z, residual A B (p, e))
    rw [complex_d, twoTerm_d]
    ext <;> simp [residual, cuffFaces, cuffBoundary, edgeInclusion, cuffToPants, difference]
      <;> abel
  deg_le h q := by
    rintro ⟨⟨x, p⟩, e, t⟩ hx
    obtain ⟨hx, hp, he, _⟩ := (complex_deg A B _ _ _ _ _ _).mp hx
    apply (twoTerm_deg (difference A B) _ _ _ _).mpr
    exact ⟨fun hn => congrArg (fun z : Cuffs => z.2.2) (hx hn),
      fun hn => by change residual A B (p, e) = 0; rw [hp hn, he hn]; exact map_zero _⟩

/-- Include the two residual groups in the edge and vertex coordinates. -/
def includeCoordinates : (V × Edges) →ₗ[R] (Cuffs × Cuffs) × (Edges × V) where
  toFun g := (((g.1, A g.1, g.1), vertexSection B g.2), (0, 0))
  map_add' g g' := by simp
  map_smul' c g := by simp

/-- Inclusion of the reduced complex. The distinguished third cuff edge
fixes the first two in the coordinates `(z,Az,z)`. -/
def embedding : Hom (twoTerm (difference A B)) (complex A B) where
  f := includeCoordinates A B
  comm := by
    apply LinearMap.ext
    rintro ⟨z, w⟩
    change includeCoordinates A B ((twoTerm (difference A B)).d (z, w)) =
      (complex A B).d (((z, A z, z), vertexSection B w), (0, 0))
    rw [twoTerm_d, complex_d]
    change V at z
    change Edges at w
    simp [includeCoordinates, Prod.ext_iff, difference, vertexSection, cuffFaces, cuffBoundary,
      edgeInclusion, cuffToPants, vertexFold, pantsFaces]
    (repeat' constructor) <;> abel
  deg_le h q := by
    rintro ⟨z, w⟩ hz
    obtain ⟨hz, hw⟩ := (twoTerm_deg _ _ _ _ _).mp hz
    apply (complex_deg A B _ _ _ _ _ _).mpr
    exact ⟨fun hn => by simp [hz hn], fun hn => by simp [hw hn], fun _ => rfl, fun _ => rfl⟩

/-- Contract the two edge coordinates against the first two cuff edges, and
the pants vertex against the third cuff vertex. -/
def contraction : ((Cuffs × Cuffs) × (Edges × V)) →ₗ[R] ((Cuffs × Cuffs) × (Edges × V)) where
  toFun := fun g => (((g.2.1.1, g.2.1.2, 0), (0, 0, g.2.2)), (0, 0))
  map_add' := by intro g g'; simp
  map_smul' := by intro c g; simp

/-- The complete cellular three-cuff cone retracts to the two-term simultaneous
holonomy difference, in quantum degree zero (X 5591–5614, 5638–5644). -/
def retract : DeformationRetract (complex A B) (twoTerm (difference A B)) where
  project := projection A B
  embed := embedding A B
  homotopy := contraction
  homotopy_deg := by
    rintro h q ⟨⟨x, p⟩, e, t⟩ hx
    obtain ⟨_, _, he, ht⟩ := (complex_deg A B _ _ _ _ _ _).mp hx
    apply (complex_deg A B _ _ _ _ _ _).mpr
    exact ⟨fun hn => by simp [he (by omega : ¬(h = 1 ∧ q = 0))],
      fun hn => by simp [ht (by omega : ¬(h = 2 ∧ q = 0))], fun _ => rfl, fun _ => rfl⟩
  project_include := by
    rintro ⟨z, u, v⟩
    change (z, residual A B (vertexSection B (u, v), 0)) = _
    ext <;> simp [residual, vertexSection]
  contract := by
    rintro ⟨⟨⟨x, y, z⟩, ⟨p, q, r⟩⟩, ⟨e, f⟩, t⟩
    change V at t
    let add (g g' : (Cuffs × Cuffs) × (Edges × V)) := g + g'
    change add ((complex A B).d (((e, f, 0), (0, 0, t)), (0, 0)))
      (contraction (R := R) ((complex A B).d (((x, y, z), (p, q, r)), ((e, f), t)))) = _
    rw [complex_d, complex_d]
    change _ = (((x, y, z), (p, q, r)), ((e, f), t)) -
      includeCoordinates A B (z, residual A B ((p, q, r), (e, f)))
    simp [add, includeCoordinates, Prod.ext_iff, contraction, residual, vertexSection, vertexFold,
      edgeInclusion, cuffToPants, cuffFaces, cuffBoundary, pantsFaces]
    abel

/-- The tested cellular cone starts in degree one exactly when its two cuff
transports have zero common fixed space (X 5606–5614). -/
theorem cohGE_iff : (complex A B).CohGE 1 ↔ ∀ z, A z = z → B z = z → z = 0 := by
  let F := difference A B
  let E := twoTerm F
  let r := retract A B
  constructor
  · intro h z ha hb
    have hE := CohGE.of_surjective r.project r.project_quasiIso.2 h
    have hd : E.d (z, 0) = 0 := by
      rw [twoTerm_d]
      simp [F, difference, ha, hb]
      rfl
    have cls : E.cls (z, 0) hd ∈ E.Hδ 0 := by
      apply Submodule.mem_iSup_of_mem (0 : ℤ)
      apply E.cls_mem_Hdeg
      apply (twoTerm_deg F _ _ _ _).mpr
      simp
    rw [hE 0 (by decide), Submodule.mem_bot] at cls
    obtain ⟨⟨u, v⟩, huv⟩ := (E.cls_eq_zero_iff_exists (z, 0) hd).mp cls
    rw [twoTerm_d] at huv
    exact (congrArg Prod.fst huv).symm
  · intro fixed
    apply CohGE.of_injective r.project r.project_quasiIso.1
    intro j hj
    apply eq_bot_iff.2
    refine iSup_le fun h ξ hξ => ?_
    obtain ⟨⟨⟨z, w⟩, hd⟩, hz, rfl⟩ := hξ
    have hw := ((twoTerm_deg F h (j-h) z w).mp hz).2 (by omega)
    have hf : F z = 0 := by
      change E.d (z, w) = 0 at hd
      rw [twoTerm_d] at hd
      exact congrArg Prod.snd hd
    have zero := fixed z (sub_eq_zero.mp (congrArg Prod.fst hf))
      (sub_eq_zero.mp (congrArg Prod.snd hf))
    apply (Submodule.mem_bot R).2
    apply (E.cls_eq_zero_iff_exists _ _).2
    exact ⟨0, by rw [map_zero, zero, hw]; rfl⟩

/-- In the two-term model a cycle consists of a kernel vector in degree
zero and an arbitrary vector in degree one, modulo the image there. -/
def twoTermCohomology (f : U →ₗ[R] V) : (twoTerm f).H ≃ₗ[R] f.ker × (V ⧸ f.range) := by
  let E := twoTerm f
  let p : E.cocycles →ₗ[R] U := (LinearMap.fst R U V).comp E.cocycles.subtype
  let v : E.cocycles →ₗ[R] V := (LinearMap.snd R U V).comp E.cocycles.subtype
  let read := (p.codRestrict f.ker (fun x => by
    obtain ⟨⟨z, w⟩, hx⟩ := x
    change E.d (z, w) = 0 at hx
    rw [twoTerm_d] at hx
    exact congrArg Prod.snd hx)).prod (f.range.mkQ.comp v)
  let H := E.coboundaries.comap E.cocycles.subtype
  have vanish : H ≤ read.ker := by
    rintro ⟨⟨z, w⟩, hx⟩ ⟨⟨u, t⟩, hu⟩
    change E.d (u, t) = (z, w) at hu
    rw [twoTerm_d] at hu
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst hu).symm
    · exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, congrArg Prod.snd hu⟩
  let q := H.liftQ read vanish
  apply LinearEquiv.ofBijective q
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro ξ hξ
    obtain ⟨⟨⟨z, w⟩, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective H ξ
    have hz : z = 0 := congrArg (fun t : f.ker × (V ⧸ f.range) => t.1.val) hξ
    have hw : Submodule.Quotient.mk (p := f.range) w = 0 := congrArg Prod.snd hξ
    obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp hw
    apply (Submodule.Quotient.mk_eq_zero H).mpr
    refine ⟨(u, 0), ?_⟩
    change E.d (u, 0) = (z, w)
    rw [twoTerm_d, hz, hu]
  · rintro ⟨z, w⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective f.range w
    have hz : E.d (z.val, v) = 0 := by
      rw [twoTerm_d, show f z.val = 0 from z.property]
      rfl
    exact ⟨E.cls (z.val, v) hz, rfl⟩

/-- The cellular cone has the common fixed vectors in degree zero and
the cokernel of the simultaneous difference in degree one. -/
def cohomology : (complex A B).H ≃ₗ[R]
    (difference A B).ker × (Edges ⧸ (difference A B).range) :=
  (LinearEquiv.ofBijective (retract A B).project.mapH (retract A B).project_quasiIso).trans
    (twoTermCohomology (difference A B))

end ExoticS4.Handles.ThreeCuff
