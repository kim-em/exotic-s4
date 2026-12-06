module

public import ExoticS4.Lib.Annular.MeridionalLiftChains
public import ExoticS4.Lib.Annular.RadialReflectedAdjunction
public import ExoticS4.Lib.Homological.DGCat.BankReading

/-!
# Foam coefficients on families in a fixed meridional presentation

The two specified input disks of F 358–368 have separate Hom complexes.
For a fixed movie presentation, use ordinary singular simplices of the space of
markings of a fixed surface with coefficients in the **complex** of input
arrows. Both the alternating singular boundary and the foam differential act.
Changing either routed disk by the marked bend of F 1519–1528 and cutting the
surface at the two meridians give commuting comparisons of these bicomplexes.
The construction precedes descent among different exterior tangles.
-/

@[expose] public noncomputable section

open CategoryTheory TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k] {A B C D : GComplex k}

/-- At fixed quantum degree the foam coefficient has its original cohomological
differential (F 205–217, 354–365). -/
def quantumCochains (A : GComplex k) (q : ℤ) : CochainComplex (ModuleCat k) ℤ :=
  CochainComplex.of (fun h => ModuleCat.of k (A.deg h q))
    (fun h => ModuleCat.ofHom (A.d.restrict (A.d_deg h q)))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
      Subtype.ext (LinearMap.congr_fun A.d_sq x.val)))

/-- A degree-preserving placement acts on the cochain coefficients of every
exterior simplex (F 354–366). -/
def Hom.quantumCochains (f : Hom A B) (q : ℤ) : A.quantumCochains q ⟶ B.quantumCochains q :=
  CochainComplex.ofHom (fun h => ModuleCat.ofHom (f.f.restrict (f.deg_le h q)))
    (fun h => by
      simp only [GComplex.quantumCochains, CochainComplex.of_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (f.comm_apply x.val)))

/-- A marked change of disk chart induces inverse cochain maps on each
quantum summand (F 354–366, 1519–1528). -/
def ChainIso.quantumCochains (e : ChainIso A B) (q : ℤ) :
    A.quantumCochains q ≅ B.quantumCochains q where
  hom := e.hom.quantumCochains q
  inv := e.inv.quantumCochains q
  hom_inv_id := HomologicalComplex.hom_ext _ _ fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (e.left_inv x.val))
  inv_hom_id := HomologicalComplex.hom_ext _ _ fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (e.right_inv x.val))

/-- Keep a specified input chart fixed (F 347–355). -/
def ChainIso.refl (A : GComplex k) : ChainIso A A :=
  ⟨Hom.id A, Hom.id A, fun _ => rfl, fun _ => rfl⟩

/-- Change the two ordered foam slots independently (F 361–365). -/
def ChainIso.tensor (e : ChainIso A B) (f : ChainIso C D) :
    ChainIso (A.tensor C) (B.tensor D) where
  hom := e.hom.tensorMap f.hom
  inv := e.inv.tensorMap f.inv
  left_inv := fun x => LinearMap.congr_fun (show
    (e.inv.tensorMap f.inv).f ∘ₗ (e.hom.tensorMap f.hom).f = LinearMap.id from
    TensorProduct.ext' fun a c => by
      change TensorProduct.map e.inv.f f.inv.f (TensorProduct.map e.hom.f f.hom.f (a ⊗ₜ c)) = a ⊗ₜ c
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, e.left_inv, f.left_inv]) x
  right_inv := fun x => LinearMap.congr_fun (show
    (e.hom.tensorMap f.hom).f ∘ₗ (e.inv.tensorMap f.inv).f = LinearMap.id from
    TensorProduct.ext' fun b d => by
      change TensorProduct.map e.hom.f f.hom.f (TensorProduct.map e.inv.f f.inv.f (b ⊗ₜ d)) = b ⊗ₜ d
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, e.right_inv, f.right_inv]) x

end ExoticS4.GComplex

namespace ExoticS4.Annular.MeridionalCut

open AlgebraicTopology Gl2 Gl2.Tangle RadialClosure
open scoped unitInterval ExoticS4.FramedLift Simplicial

variable {k : Type} [CommRing k]

/-- Singular families in a fixed presentation with a fixed complex of input
arrows at quantum degree `q` (F 354–365). Singular degree increases to the
left and foam degree increases to the right. -/
abbrev foamChains (W : TopCat.{0}) (A : GComplex k) (q : ℤ) :=
  ((singularChainComplexFunctor (CochainComplex (ModuleCat k) ℤ)).obj
    (A.quantumCochains q)).obj W

variable {W V : TopCat.{0}} {A B : GComplex k}

/-- Change the marking and act on the disk coefficients in the fixed
presentation. The components are maps of foam cochain complexes, in every singular
degree (F 354–368). -/
def placeFoamChains (u : W ⟶ V) (f : GComplex.Hom A B) (q : ℤ) :
    foamChains W A q ⟶ foamChains V B q :=
  let F := singularChainComplexFunctor (CochainComplex (ModuleCat k) ℤ)
  (F.obj _).map u ≫ (F.map (f.quantumCochains q)).app V

/-- Marking transport and action on a nonclosed disk input commute strictly in
this fixed presentation (F 354–366). -/
theorem placeFoamChains_natural (u : W ⟶ V) (f : GComplex.Hom A B) (q : ℤ) :
    placeFoamChains u f q =
      let F := singularChainComplexFunctor (CochainComplex (ModuleCat k) ℤ)
      (F.map (f.quantumCochains q)).app W ≫ (F.obj _).map u :=
  ((singularChainComplexFunctor _).map (f.quantumCochains q)).naturality u

/-- Evaluation on a specific singular simplex changes its full lift family
and applies the disk map to the actual coefficient (F 354–366). -/
theorem placeFoamChains_simplex (u : W ⟶ V) (f : GComplex.Hom A B) (q : ℤ)
    {n : ℕ} (s : (TopCat.toSSet.obj W) _⦋n⦌) :
    (TopCat.toSSet.obj W).ιChainComplex s ≫ (placeFoamChains u f q).f n =
      f.quantumCochains q ≫
        (TopCat.toSSet.obj V).ιChainComplex ((TopCat.toSSet.map u).app _ s) := by
  change _ ≫ ((SSet.chainComplexMap (TopCat.toSSet.map u) (A.quantumCochains q)).f n ≫
    Limits.Sigma.map (fun _ => f.quantumCochains q)) = _
  rw [← Category.assoc, SSet.ι_chainComplexMap_f]
  exact Limits.Sigma.ι_map _ _

/-- A specified singular family and one homogeneous foam chain in its
coefficient complex (F 354–365). -/
def foamSimplex {n : ℕ} {h q : ℤ} (s : (TopCat.toSSet.obj W) _⦋n⦌) (v : A.deg h q) :
    ((foamChains W A q).X n).X h :=
  (((TopCat.toSSet.obj W).ιChainComplex (R := A.quantumCochains q) s).f h).hom v

/-- On an actual generator the sewn coefficient is the disk chain map,
also when its matrix has nonzero commutator (F 354–365). -/
theorem placeFoamChains_apply (u : W ⟶ V) (f : GComplex.Hom A B)
    {n : ℕ} {h q : ℤ} (s : (TopCat.toSSet.obj W) _⦋n⦌) (v : A.deg h q) :
    (((placeFoamChains u f q).f n).f h).hom (foamSimplex s v) =
      foamSimplex ((TopCat.toSSet.map u).app _ s) ⟨f.f v, f.deg_le h q v.property⟩ :=
  congrArg (fun m => (m.f h).hom v) (placeFoamChains_simplex u f q s)

/-- The singular summand of a single marking family retains every foam
coefficient. Projection to that very simplex is a left inverse (F 354–366). -/
theorem foamSimplex_injective {n : ℕ} {h q : ℤ} (s : (TopCat.toSSet.obj W) _⦋n⦌) :
    Function.Injective (foamSimplex (A := A) (h := h) (q := q) s) := by
  classical
  let proj := Limits.Sigma.π (fun _ : (TopCat.toSSet.obj W) _⦋n⦌ => A.quantumCochains q) s
  exact Function.LeftInverse.injective (g := (proj.f h).hom) fun v =>
    congrArg (fun m => (m.f h).hom v) (Limits.Sigma.ι_π_eq_id
      (fun _ : (TopCat.toSSet.obj W) _⦋n⦌ => A.quantumCochains q) s)

/-- The vertical boundary of a marked simplex vanishes exactly when the
original homogeneous foam is closed (F 354–366, 578–586). -/
theorem foamSimplex_closed_iff {n : ℕ} {h q : ℤ} (s : (TopCat.toSSet.obj W) _⦋n⦌)
    (v : A.deg h q) : (((foamChains W A q).X n).d h (h + 1)).hom (foamSimplex s v) = 0 ↔
      A.d v = 0 := by
  let inc := (TopCat.toSSet.obj W).ιChainComplex (R := A.quantumCochains q) s
  have eqn : (((foamChains W A q).X n).d h (h + 1)).hom (foamSimplex s v) =
      foamSimplex s (⟨A.d v, A.d_deg h q v v.property⟩ : A.deg (h + 1) q) := by
    have d : (A.quantumCochains q).d h (h + 1) = ModuleCat.ofHom (A.d.restrict (A.d_deg h q)) :=
      by simp only [GComplex.quantumCochains, CochainComplex.of_d]
    exact (congrArg (fun m => m.hom v) (inc.comm h (h + 1))).trans
      (congrArg (fun m => (inc.f (h + 1)).hom (m.hom v)) d)
  rw [eqn, ← (inc.f (h + 1)).hom.map_zero]
  exact (foamSimplex_injective (A := A) s).eq_iff.trans Subtype.ext_iff

variable (T : ThomModel) (S : SurfaceData (I × SolidTorus))

/-- Sewing the two actual meridional lift families while bending their two
independent disk slots. One slot uses the marked right bend and the other
the reflected left bend. The resulting isomorphism is before substitution
over varying exterior tangles (F 354–368, 427–435, 1519–1528). -/
def sewFoamFamilies {R U V : Type} [CommRing R] [Algebra k R] [Invertible (2 : R)]
    {P : Pigments R}
    (K : Cx (FoamCat P k U)) (L : Cx (FoamCat P k (U ⊕ Unit)))
    (M : Cx (FoamCat P k (V ⊕ Unit))) (N : Cx (FoamCat P k V)) (q : ℤ) :
    foamChains (TopCat.of (MatchedLifts T S))
        ((FoamCat.homComplex ((Cx.map place).obj K) L).tensor
          (FoamCat.homComplex ((Cx.map leftClose).obj M) N)) q ≅
      foamChains (TopCat.of (FramedLift T S))
        ((FoamCat.homComplex K ((Cx.map RadialClosure.close).obj L)).tensor
          (FoamCat.homComplex M ((Cx.map place).obj N))) q :=
  let F := singularChainComplexFunctor (CochainComplex (ModuleCat k) ℤ)
  (F.obj _).mapIso (TopCat.isoOfHomeo (liftHomeomorph T S).symm) ≪≫
    (F.mapIso (((gradedMate K L).tensor (gradedLeftMate M N)).quantumCochains q)).app _

end ExoticS4.Annular.MeridionalCut
