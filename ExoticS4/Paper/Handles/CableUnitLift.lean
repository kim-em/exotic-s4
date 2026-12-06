/-
The stage-zero cable unit calculation (X l.5975–6007).
-/
module

public import ExoticS4.Paper.Handles.Sewing
public import ExoticS4.Lib.Homological.DGCat.BarProduct
public import ExoticS4.Lib.Homological.DGCat.BarModuleFiltration
public import ExoticS4.Lib.Strict.TraceComplex

/-! # The cable unit through the all-even trace

At stage zero, the two maps through the collar and the all-even trace have
cofibers of bound one. The remaining diagonal blocks yield the weaker bound
zero. The construction works after an arbitrary connective right-module test.
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles

open GComplex

variable {k : Type} [Field k]

/-- At stage zero the all-even block is a summand. The other diagonal blocks
can contribute in degree zero (X l.5975–5983, 6001–6003). -/
private theorem cableBlock_cofiber {A B E : GComplex k}
    (join : Hom (A.prod B) E) (hjoin : join.QuasiIso) (hB : B.CohGE 0) :
    (cone (join.comp (Hom.inl A B))).CohGE 0 := by
  apply (join.comp (Hom.inl A B)).cone_cohGE_of_exact
  · intro m hm η hη
    obtain ⟨ξ, rfl⟩ := hjoin.2 η
    obtain ⟨ξ, hξ, hξmap⟩ := join.exists_mem_Hδ_of_mapH_mem hη
    let fst := Hom.fst A B
    let snd := Hom.snd A B
    have hz : snd.mapH ξ = 0 := by simpa [hB m hm] using snd.mapH_mem_Hδ hξ
    have he : (Hom.inl A B).mapH (fst.mapH ξ) = ξ := by
      apply (prod_jointlyQuasiIso A B).1
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := exists_cls ξ
      have hz0 : B.cls 0 (map_zero B.d) = 0 :=
        (cls_eq_zero_iff_exists B 0 _).mpr ⟨0, map_zero _⟩
      exact Prod.ext rfl (by simpa [snd, Hom.mapH_cls, Hom.inl, Hom.snd, hz0] using hz.symm)
    exact ⟨fst.mapH ξ, fst.mapH_mem_Hδ hξ,
      (Hom.mapH_comp _ _ _).trans ((congrArg join.mapH he).trans hξmap)⟩
  · intro m hm ξ hξ hz
    rw [Hom.mapH_comp] at hz
    have hz' := hjoin.1 (hz.trans (map_zero join.mapH).symm)
    have h : (Hom.fst A B).mapH ((Hom.inl A B).mapH ξ) = ξ := by
      obtain ⟨a, ha, rfl⟩ := exists_cls ξ
      rfl
    exact h.symm.trans (hz' ▸ map_zero (Hom.fst A B).mapH)

variable {C : DGCat k} {R J : C.LeftModule}

/-- Build the pointed cable resolution from its tested geometric layers and
the three stage-zero maps. The first two cone bounds are the ordinary band
unit and the adjunction-unit estimates, both before adding the other blocks
(X l.5975–6007). -/
def CableResolution.ofEvenBlock (unit : J.Hom R)
    (layer : ℕ → C.LeftModule) (hLayer : ∀ n, (layer n).HasRelativeBound 0)
    (tested : ∀ T : C.RightModule, T.CohGE 0 →
      ∃ F : Filtration (DGCat.barTensor T R),
        QuasiIsomorphic (DGCat.barTensor T (layer 0)) (F.stage 0) ∧
        (∀ n, QuasiIsomorphic (DGCat.barTensor T (layer (n + 1))) (cone (F.next n))) ∧
        ∃ (bands even other : GComplex k)
          (bandUnit : Hom (DGCat.barTensor T J) bands) (adjUnit : Hom bands even)
          (join : Hom (even.prod other) (F.stage 0)),
          (cone bandUnit).CohGE 1 ∧ (cone adjUnit).CohGE 1 ∧ other.CohGE 0 ∧ join.QuasiIso ∧
          (F.incl 0).comp ((join.comp (Hom.inl even other)).comp (adjUnit.comp bandUnit)) =
            DGCat.barMap T unit) : CableResolution unit where
  targetLayer := layer
  target_layer_bound := hLayer
  target_filtration T hT := by
    obtain ⟨F, hzero, hpos, bands, even, other, bandUnit, adjUnit, join,
      hBand, hAdj, hOther, hJoin, hUnit⟩ := tested T hT
    exact ⟨F, hzero, hpos, (join.comp (Hom.inl even other)).comp (adjUnit.comp bandUnit), hUnit,
      (adjUnit.comp bandUnit).cone_comp_cohGE _
        ((bandUnit.cone_comp_cohGE adjUnit hBand hAdj).mono (by decide))
        (cableBlock_cofiber join hJoin hOther)⟩

/-- Test a single localized counit tower, then read it in the geometric
cable module. The signed reading is a quasi-isomorphism of left modules over
the common coefficient category. For the regular source, the marking is
checked on its identity at the empty cut (X l.5906–5919, 5975–6010). -/
def CableResolution.ofCounitFiltration {A : C.LeftModule} (a : C.Obj)
    (x : (R.obj a).V) (hx : (R.obj a).d x = 0) (hxdeg : x ∈ (R.obj a).deg 0 0)
    (F : A.Filtration) (read : A.Hom R) (hread : ∀ b, (read.app b).QuasiIso)
    (hLayer : ∀ n, (F.layer n).HasRelativeBound 0)
    (u₀ : (C.yoneda a).Hom (F.stage 0))
    (h₀ : (DGCat.LeftModule.cone u₀).HasRelativeBound 0)
    (mark : (read.app a).f (((F.incl 0).app a).f ((u₀.app a).f (C.id a))) = x) :
    CableResolution (R.ofElement a x hx hxdeg) where
  targetLayer := F.layer
  target_layer_bound := hLayer
  target_filtration T hT := by
    let r := DGCat.barMap T read
    let H := (F.test T).postcompose r (DGCat.barMap_quasiIso T read hread)
    refine ⟨H, ⟨_, Hom.id _, Hom.id _, (Hom.id _).quasiIso_of_bijective Function.bijective_id,
      (Hom.id _).quasiIso_of_bijective Function.bijective_id⟩, F.test_layer T,
      DGCat.barMap T u₀, ?_, CohGE.of_injective _ (DGCat.leftBarCone_quasiIso T u₀).1 (h₀ T hT)⟩
    apply Hom.ext
    apply LinearMap.ext
    intro y
    change r.f ((DGCat.barMap T (F.incl 0)).f ((DGCat.barMap T u₀).f y)) = _
    rw [DGCat.barMap_f, DGCat.barMap_f, DGCat.barMapV_comp, DGCat.barMap_f, DGCat.barMapV_comp]
    apply DGCat.barMapV_congr
    intro b f
    have h := u₀.app_actL a b f (C.id a)
    change (u₀.app b).f (C.compL a a b f (C.id a)) =
      (F.stage 0).actL a b f ((u₀.app a).f (C.id a)) at h
    rw [C.compL_id] at h
    exact (congrArg (fun v => (read.app b).f (((F.incl 0).app b).f v)) h).trans
      ((congrArg (read.app b).f ((F.incl 0).app_actL a b f _)).trans
        ((read.app_actL a b f _).trans (congrArg (R.actL a b f) mark)))

/-- The localized geometric input for the pointed cable counit
(X l.5906–5919, 5975–6010). The signed reading uses the common leg action
on the normalized counit model and on the actual cable. -/
structure CableCounit (R : C.LeftModule) (a : C.Obj) (x : (R.obj a).V) where
  /-- The coefficient module of the resolved twisted trace. -/
  model : C.LeftModule
  /-- The module tower of normalized counit skeleta. -/
  filtration : model.Filtration
  /-- The localized, signed comparison to the actual cable module. -/
  read : model.Hom R
  read_quasiIso : ∀ b, (read.app b).QuasiIso
  layer_bound : ∀ n, (filtration.layer n).HasRelativeBound 0
  /-- The stage-zero unit through the band trace and the all-even summand. -/
  unit : (C.yoneda a).Hom (filtration.stage 0)
  unit_cofiber_bound : (DGCat.LeftModule.cone unit).HasRelativeBound 0
  mark : (read.app a).f (((filtration.incl 0).app a).f ((unit.app a).f (C.id a))) = x

/-- The chain-level marked counit data give the pointed tested resolution
used in Proposition 9.3 (X l.5994–6010). -/
def CableCounit.resolution {a : C.Obj} {x : (R.obj a).V} (B : CableCounit R a x)
    (hx : (R.obj a).d x = 0) (hxdeg : x ∈ (R.obj a).deg 0 0) :
    CableResolution (R.ofElement a x hx hxdeg) :=
  CableResolution.ofCounitFiltration a x hx hxdeg B.filtration B.read B.read_quasiIso
    B.layer_bound B.unit B.unit_cofiber_bound B.mark

end ExoticS4.Handles
