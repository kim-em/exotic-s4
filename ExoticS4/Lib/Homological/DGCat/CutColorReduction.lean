module

public import ExoticS4.Lib.Homological.DGCat.ColorHomRoof
public import ExoticS4.Lib.Homological.DGCat.RightBarCone

/-! # From coalesced cut Homs to the two shorter-list inclusions

At a fixed pair of ends from the shorter list, F l.2127–2142 tests the
comparison on the residue and on the shifted residue. The shift here is
the bidegree of the shade parameter in X l.5074–5078. The coefficient
sequence can be taken on a model computing derived reduction.
-/

@[expose] public section

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k] {A B E : GComplex k}

/-- The two layers of a cochain-flat model of a marked common-list Hom.
The bottom layer represents multiplication by the infinitesimal on its
residue. No splitting of the differential is required. -/
structure CutHomLayers (E B : GComplex k) where
  /-- The shifted residue included as the image of multiplication by the shade parameter. -/
  infinitesimal : Hom B.etaShift E
  /-- The quotient map to the coalesced Hom on the chosen coefficient model. -/
  reduce : Hom E B
  infinitesimal_injective : Function.Injective infinitesimal.f
  reduce_surjective : Function.Surjective reduce.f
  exact_layers : Function.Exact infinitesimal.f reduce.f

/-- In a short exact sequence, acyclicity of the two outside complexes
implies acyclicity of the middle one. -/
private theorem acyclic_of_layers {I E B : GComplex k}
    (i : Hom I E) (r : Hom E B) (hi : Function.Injective i.f)
    (hr : Function.Surjective r.f) (he : Function.Exact i.f r.f)
    (hI : I.Acyclic) (hB : B.Acyclic) : E.Acyclic := by
  apply acyclic_of_cycles_bound
  intro x hx
  obtain ⟨v, hv⟩ := hB.cycle_bounds (r.f x) (r.map_closed hx)
  obtain ⟨w, hw⟩ := hr v
  have hz : r.f (x - E.d w) = 0 := by rw [map_sub, r.comm_apply, hw, hv, sub_self]
  obtain ⟨y, hy⟩ := (he _).mp hz
  have hy' : I.d y = 0 := hi (by
    rw [i.comm_apply, hy, map_sub, hx, E.d_d, sub_self, map_zero])
  obtain ⟨u, hu⟩ := hI.cycle_bounds y hy'
  exact ⟨w + i.f u, by rw [map_add, ← i.comm_apply, hu, hy, add_sub_cancel]⟩

/-- The comparison on the coalesced Hom implies the comparison over the
dual numbers. Both maps of the cone's coefficient layers are obtained
from the *same* reduced map (F l.2127–2142). -/
theorem CutHomLayers.quasiIso (L : CutHomLayers E B) (f : Hom A.dualNumbers E)
    (f₀ : Hom A B) (h₀ : f₀.QuasiIso)
    (reduce_f : ∀ x, L.reduce.f (f.f x) = f₀.f x.1)
    (infinitesimal_f : ∀ x, f.f (0, x) = L.infinitesimal.f (f₀.f x)) :
    f.QuasiIso := by
  let fη : Hom A.etaShift B.etaShift := ⟨f₀.f, f₀.comm,
    fun h q => f₀.deg_le (h - 2) (q + 2)⟩
  let i : Hom (cone fη) (cone f) :=
    { f := LinearMap.prodMap (LinearMap.inr k A.V A.V) L.infinitesimal.f
      comm := LinearMap.ext fun ⟨x, y⟩ => by
        simp [cone, fη, dualNumbers, prod, L.infinitesimal.comm_apply, infinitesimal_f]
      deg_le := fun h q x hx => ⟨⟨Submodule.zero_mem _, hx.1⟩,
        L.infinitesimal.deg_le h q hx.2⟩ }
  let r : Hom (cone f) (cone f₀) :=
    { f := LinearMap.prodMap (LinearMap.fst k A.V A.V) L.reduce.f
      comm := LinearMap.ext fun ⟨⟨x, y⟩, z⟩ => by
        simp [cone, dualNumbers, prod, reduce_f, L.reduce.comm_apply]
      deg_le := fun h q x hx => ⟨hx.1.1, L.reduce.deg_le h q hx.2⟩ }
  have hi : Function.Injective i.f := fun x y h =>
    Prod.ext (congrArg (fun z : (cone f).V => z.1.2) h)
      (L.infinitesimal_injective (congrArg (fun z : (cone f).V => z.2) h))
  have hr : Function.Surjective r.f := fun ⟨x, y⟩ =>
    match L.reduce_surjective y with
    | ⟨z, hz⟩ => ⟨((x, 0), z), Prod.ext rfl hz⟩
  have he : Function.Exact i.f r.f := fun ⟨⟨x, y⟩, z⟩ =>
    ⟨fun h =>
      match (L.exact_layers z).mp (congrArg (fun v : (cone f₀).V => v.2) h) with
      | ⟨t, ht⟩ => ⟨(y, t),
          Prod.ext (Prod.ext (congrArg (fun v : (cone f₀).V => v.1) h).symm rfl) ht⟩,
      fun ⟨⟨a, b⟩, h⟩ => h ▸
        (show r.f (i.f (a, b)) = 0 from
          Prod.ext rfl ((L.exact_layers _).mpr ⟨b, rfl⟩))⟩
  exact f.quasiIso_of_acyclic_cone
    (acyclic_of_layers i r hi hr he (fη.acyclic_cone h₀) (f₀.acyclic_cone h₀))

end ExoticS4.GComplex

namespace ExoticS4.DGCat

open GComplex

variable {k : Type} [CommRing k] {C U : DGCat k}

/-- Residue and infinitesimal readings of a shorter-list inclusion at all
its fixed ends. The map `residue` is the geometric coalescence comparison
in F l.1672–1685, 2055–2086, 2136–2142, on the same signed framed ends.
For a common list both shorter lists use this criterion independently.
The functor is permitted to move objects in the ambient category. -/
structure CutColorInclusion (C U : DGCat k) where
  /-- The inclusion of the indicated shorter list into the common list. -/
  incl : DGFunctor C.dualNumbers U
  /-- The residue Hom at the two fixed ends after identifying coincident shades. -/
  reduced : C.Obj → C.Obj → GComplex k
  /-- The exact coefficient layers at each pair of included ends. -/
  layers : ∀ a b, CutHomLayers (U.Hom (incl.obj a) (incl.obj b)) (reduced a b)
  /-- The shorter-list Hom comparison at coincidence, at the same fixed ends. -/
  residue : ∀ a b, GComplex.Hom (C.Hom a b) (reduced a b)
  residue_equiv : ∀ a b, (residue a b).QuasiIso
  reduce_incl : ∀ a b (x : (C.Hom a b).dualNumbers.V),
    ((layers a b).reduce).f ((incl.map a b).f x) = (residue a b).f x.1
  infinitesimal_incl : ∀ a b (x : (C.Hom a b).V),
    (incl.map a b).f (0, x) = (layers a b).infinitesimal.f ((residue a b).f x)
  scalar_left : ∀ a b c x y,
    ((layers a c).infinitesimal.f ((layers a c).reduce.f (U.compL _ _ _ y x))) =
      U.compL _ _ _ ((layers b c).infinitesimal.f ((layers b c).reduce.f y)) x
  scalar_right : ∀ a b c x y,
    ((layers a c).infinitesimal.f ((layers a c).reduce.f (U.compL _ _ _ y x))) =
      U.compL _ _ _ y ((layers a b).infinitesimal.f ((layers a b).reduce.f x))

/-- The short exact coefficient model and the marked residue comparison
construct the full Hom marking used by the unprojected page arrow
(F l.2127–2142, X l.7739–7745, 7997–8001). -/
def CutColorInclusion.toColorHomMarking (I : CutColorInclusion C U) : ColorHomMarking C U where
  incl := I.incl
  hom_equiv a b := (I.layers a b).quasiIso _ _ (I.residue_equiv a b)
    (I.reduce_incl a b) (I.infinitesimal_incl a b)
  eta a b :=
    let L := I.layers a b
    L.infinitesimal.comp ⟨L.reduce.f, L.reduce.comm, fun h q => L.reduce.deg_le (h - 2) (q + 2)⟩
  square_zero a b x := by
    change (I.layers a b).infinitesimal.f ((I.layers a b).reduce.f
      ((I.layers a b).infinitesimal.f ((I.layers a b).reduce.f x))) = 0
    rw [((I.layers a b).exact_layers _).mpr ⟨_, rfl⟩, map_zero]
  scalar_left := I.scalar_left
  scalar_right := I.scalar_right
  linear_eta a b x := (I.infinitesimal_incl a b x.1).trans
    (congrArg (I.layers a b).infinitesimal.f (I.reduce_incl a b x).symm)

/-- The reduction stored in the Hom roof is the geometric residue map
after identifying its codomain by the coalesced comparison
(F l.2136–2142, X l.7739–7745). -/
theorem CutColorInclusion.reduce_mapH (I : CutColorInclusion C U) (a b : C.Obj)
    (x : (U.Hom (I.incl.obj a) (I.incl.obj b)).H) :
    (I.layers a b).reduce.mapH x =
      (I.residue a b).mapH (I.toColorHomMarking.reduction a b x) := by
  let y := (I.toColorHomMarking.coord a b).symm x
  calc
    _ = (I.layers a b).reduce.mapH ((I.incl.map a b).mapH y) :=
      congrArg (I.layers a b).reduce.mapH
        ((I.toColorHomMarking.coord a b).apply_symm_apply x).symm
    _ = _ := (GComplex.Hom.mapH_comp _ _ y).symm.trans
      ((GComplex.Hom.mapH_congr (I.reduce_incl a b) y).trans
        (GComplex.Hom.mapH_comp _ _ y))

end ExoticS4.DGCat
