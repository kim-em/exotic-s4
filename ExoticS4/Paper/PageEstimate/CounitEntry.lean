module

public import ExoticS4.Lib.Homological.DGCat.RelativeBarCounit
public import ExoticS4.Lib.Strict.BarComposeMap
public import ExoticS4.Lib.Strict.BimoduleTwist

/-! # The regular collar entry in the page counit -/

@[expose] public noncomputable section

namespace ExoticS4.Strict.Bimodule

open DGCat TensorProduct

variable {k : Type} [CommRing k] {L D P Q : DGCat k}
  (F : DGFunctor L D) (A : Bimodule P D) (B : Bimodule D Q)

private theorem restrictedTail_map {X Y : D.LeftModule}
    (g : ∀ a, (X.obj a).V →ₗ[k] (Y.obj a).V) :
    ∀ (n : ℕ) (c : L.Obj) (t : (barT (F.restrictLeft X) n c).V),
    (F.pushBarT
      (L₁ := F.restrictLeft Y) (L₂ := Y) ⟨fun a => GComplex.Hom.id (Y.obj (F.obj a)),
        fun _ _ _ _ => rfl⟩ n c).f (mapT false (fun a => g (F.obj a)) n c t) =
      mapT false g n (F.obj c)
        ((F.pushBarT
          (L₁ := F.restrictLeft X) (L₂ := X) ⟨fun a => GComplex.Hom.id (X.obj (F.obj a)),
            fun _ _ _ _ => rfl⟩ n c).f t)
  | 0, _, _ => rfl
  | n + 1, c, t => by
    let pushX := F.pushBarT (L₁ := F.restrictLeft X) (L₂ := X)
      ⟨fun a => GComplex.Hom.id (X.obj (F.obj a)), fun _ _ _ _ => rfl⟩
    let pushY := F.pushBarT (L₁ := F.restrictLeft Y) (L₂ := Y)
      ⟨fun a => GComplex.Hom.id (Y.obj (F.obj a)), fun _ _ _ _ => rfl⟩
    suffices h :
        (pushY (n + 1) c).f ∘ₗ mapT false (fun a => g (F.obj a)) (n + 1) c =
          mapT false g (n + 1) (F.obj c) ∘ₗ (pushX (n + 1) c).f from
      LinearMap.congr_fun h t
    refine barStep_ext (W := barT (F.restrictLeft X) n) (c := c) fun a f z => ?_
    change (pushY (n + 1) c).f
        (mapStep false (mapT false (fun a => g (F.obj a)) n) c
          (barGen L (barT (F.restrictLeft X) n) c a f z)) =
      mapStep false (mapT false g n) (F.obj c)
        ((pushX (n + 1) c).f (barGen L (barT (F.restrictLeft X) n) c a f z))
    simp only [mapStep_gen, spar_false, pushX, pushY, DGFunctor.pushBarT_gen]
    exact congrArg (barGen D (barT Y n) (F.obj c) (F.obj a) ((F.map a c).f f))
      (restrictedTail_map g n a z)

/-- The coend with both bank coefficients restricted along the same placement maps
to the full coend. The map pushes every internal arrow forward along the placement
and retains the two exterior actions (X l.6852–6863). -/
def restrictedTensorComparison :
    ((A.restrictTarget F).tensor (B.restrictSource F)).Hom (A.tensor B) where
  app x y := F.restrictedBarComparison (B.right y) (A.left x)
  natural_left x y z g v := by
    change (F.restrictedBarComparison (B.right z) (A.left x)).f
        (TensorProduct.lift ((A.restrictTarget F).barActL (B.restrictSource F) x y z) (g ⊗ₜ v)) =
      TensorProduct.lift (A.barActL B x y z)
        (g ⊗ₜ (F.restrictedBarComparison (B.right y) (A.left x)).f v)
    erw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    change (F.restrictedBarComparison (B.right z) (A.left x)).f
        (barMapFirst (fun a => (B.left (F.obj a)).actL y z g) (F.restrictLeft (A.left x)) v) =
      barMapFirst (fun a => (B.left a).actL y z g) (A.left x)
        ((F.restrictedBarComparison (B.right y) (A.left x)).f v)
    let sourceAct := barMapFirst (M := F.restrictRight (B.right y))
      (M' := F.restrictRight (B.right z)) (fun a => (B.left (F.obj a)).actL y z g)
      (F.restrictLeft (A.left x))
    let targetAct := barMapFirst (M := B.right y) (M' := B.right z)
      (fun a => (B.left a).actL y z g) (A.left x)
    suffices h : (F.restrictedBarComparison (B.right z) (A.left x)).f ∘ₗ sourceAct =
        targetAct ∘ₗ (F.restrictedBarComparison (B.right y) (A.left x)).f from
      LinearMap.congr_fun h v
    apply barTensor_ext
    intro s w
    simp only [LinearMap.comp_apply, sourceAct, targetAct,
      DGFunctor.restrictedBarComparison, DGFunctor.pushBarTensor_incl]
    erw [barMapFirst_incl, barMapFirst_incl, DGFunctor.pushBarTensor_incl]
    apply congrArg (barLayerIncl (B.right z) (A.left x) s)
    let push (b : Q.Obj) := F.pushBarLayer
      (M₁ := F.restrictRight (B.right b)) (M₂ := B.right b)
      ⟨fun a => GComplex.Hom.id ((B.right b).obj (F.obj a)), fun _ _ _ _ => rfl⟩
      (L₁ := F.restrictLeft (A.left x)) (L₂ := A.left x)
      ⟨fun a => GComplex.Hom.id ((A.left x).obj (F.obj a)), fun _ _ _ _ => rfl⟩ s
    suffices h : (push z).f ∘ₗ
        mapFirstLayerW (fun a => (B.left (F.obj a)).actL y z g) (barT (F.restrictLeft (A.left x)) s)
      = mapFirstLayerW (fun a => (B.left a).actL y z g) (barT (A.left x) s) ∘ₗ (push y).f from
      LinearMap.congr_fun h w
    apply layerW_ext
    intro a m t
    let word := layerGen (F.restrictRight (B.right y))
      (barT (F.restrictLeft (A.left x)) s) a m t
    change (push z).f
        (mapFirstLayerW (fun a => (B.left (F.obj a)).actL y z g)
          (barT (F.restrictLeft (A.left x)) s) word) =
      mapFirstLayerW (fun a => (B.left a).actL y z g) (barT (A.left x) s) ((push y).f word)
    dsimp only [push, word]
    erw [mapFirstLayerW_gen, DGFunctor.pushBarLayer_gen, DGFunctor.pushBarLayer_gen,
      mapFirstLayerW_gen]
    rfl
  natural_right x x' y v f := by
    change (F.restrictedBarComparison (B.right y) (A.left x)).f
        (TensorProduct.lift ((A.restrictTarget F).barActR ((B.restrictSource F).right y) x x')
          (v ⊗ₜ f)) =
      TensorProduct.lift (A.barActR (B.right y) x x')
        ((F.restrictedBarComparison (B.right y) (A.left x')).f v ⊗ₜ f)
    erw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    change (F.restrictedBarComparison (B.right y) (A.left x)).f
        (barMapV false (F.restrictRight (B.right y)) (L := F.restrictLeft (A.left x'))
          (L' := F.restrictLeft (A.left x)) (fun a => ((A.right (F.obj a)).actR x x').flip f) v) =
      barMapV false (B.right y) (L := A.left x') (L' := A.left x)
        (fun a => ((A.right a).actR x x').flip f)
        ((F.restrictedBarComparison (B.right y) (A.left x')).f v)
    let sourceAct := barMapV false (F.restrictRight (B.right y))
      (L := F.restrictLeft (A.left x')) (L' := F.restrictLeft (A.left x))
      (fun a => ((A.right (F.obj a)).actR x x').flip f)
    let targetAct := barMapV false (B.right y) (L := A.left x') (L' := A.left x)
      (fun a => ((A.right a).actR x x').flip f)
    suffices h : (F.restrictedBarComparison (B.right y) (A.left x)).f ∘ₗ sourceAct =
        targetAct ∘ₗ (F.restrictedBarComparison (B.right y) (A.left x')).f from
      LinearMap.congr_fun h v
    apply barTensor_ext
    intro s w
    simp only [LinearMap.comp_apply, sourceAct, targetAct,
      DGFunctor.restrictedBarComparison, DGFunctor.pushBarTensor_incl]
    erw [barMapV_incl, barMapV_incl, DGFunctor.pushBarTensor_incl]
    apply congrArg (barLayerIncl (B.right y) (A.left x) s)
    let push (b : P.Obj) := F.pushBarLayer
      (M₁ := F.restrictRight (B.right y)) (M₂ := B.right y)
      ⟨fun a => GComplex.Hom.id ((B.right y).obj (F.obj a)), fun _ _ _ _ => rfl⟩
      (L₁ := F.restrictLeft (A.left b)) (L₂ := A.left b)
      ⟨fun a => GComplex.Hom.id ((A.left b).obj (F.obj a)), fun _ _ _ _ => rfl⟩ s
    suffices h : (push x).f ∘ₗ
        mapLayer false (F.restrictRight (B.right y)) (L := F.restrictLeft (A.left x'))
          (L' := F.restrictLeft (A.left x)) (fun a => ((A.right (F.obj a)).actR x x').flip f) s =
      mapLayer false (B.right y) (L := A.left x') (L' := A.left x)
        (fun a => ((A.right a).actR x x').flip f) s ∘ₗ (push x').f from
      LinearMap.congr_fun h w
    apply layerW_ext
    intro a m t
    let word := layerGen (F.restrictRight (B.right y))
      (barT (F.restrictLeft (A.left x')) s) a m t
    change (push x).f
        (mapLayer false (F.restrictRight (B.right y)) (L := F.restrictLeft (A.left x'))
          (L' := F.restrictLeft (A.left x))
          (fun a => ((A.right (F.obj a)).actR x x').flip f) s word)
      = mapLayer false (B.right y) (L := A.left x') (L' := A.left x)
          (fun a => ((A.right a).actR x x').flip f) s ((push x').f word)
    dsimp only [push, mapLayer, word]
    erw [mapLayerW_gen, DGFunctor.pushBarLayer_gen, DGFunctor.pushBarLayer_gen, mapLayerW_gen]
    simp only [par_false]
    exact congrArg (layerGen (B.right y) (barT (A.left x) s) (F.obj a) m)
      (restrictedTail_map F (X := A.left x') (Y := A.left x)
        (fun a => ((A.right a).actR x x').flip f) s a t)

/-- The counit sends each pair of bank arrows to the same pair at the placed label
(X l.6862–6864). -/
theorem restrictedTensorComparison_pair (x : P.Obj) (y : Q.Obj) (a : L.Obj)
    (g : (B.obj (F.obj a) y).V) (f : (A.obj x (F.obj a)).V) :
    ((restrictedTensorComparison F A B).app x y).f
      ((barPair ((B.restrictSource F).right y) ((A.restrictTarget F).left x) a).f (g ⊗ₜ f)) =
      (barPair (B.right y) (A.left x) (F.obj a)).f (g ⊗ₜ f) :=
  F.restrictedBarComparison_pair (B.right y) (A.left x) a g f

end ExoticS4.Strict.Bimodule

namespace ExoticS4.PageCalculation

open DGCat Strict TensorProduct

variable {k : Type} [Field k] {L D P Q : DGCat k}
  (place : DGFunctor L D) (i : DGFunctor D P) (j : DGFunctor D Q)

/-- The regular block in (11.1) maps to the page coend (11.2) by placing its
collar parameter on the page. Here the bank coefficients are the pullbacks
of the actual page coefficients along the placement (X l.6852–6864). -/
abbrev regularCapEntry :=
  Bimodule.restrictedTensorComparison place
    ((Bimodule.diagonal P).restrictTarget i) (Bimodule.ofFunctor j)

/-- The regular generator of (11.1) at the vacuum pair, represented by the
two identity arrows at the unit collar (X l.6857–6863). -/
def regularVacuum (unit : L.Obj) :
    (Bimodule.tensorObj (((Bimodule.diagonal P).restrictTarget i).restrictTarget place)
      ((Bimodule.ofFunctor j).restrictSource place)
      (i.obj (place.obj unit)) (j.obj (place.obj unit))).V :=
  (barPair (((Bimodule.ofFunctor j).restrictSource place).right (j.obj (place.obj unit)))
    ((((Bimodule.diagonal P).restrictTarget i).restrictTarget place).left (i.obj (place.obj unit)))
    unit).f
      (Q.id (j.obj (place.obj unit)) ⊗ₜ P.id (i.obj (place.obj unit)))

/-- The cap entry specified by the two identity arrows at the empty page.
Its reading as the pasted empty fillings uses the transverse cap comparison
(X l.6862–6866). -/
def emptyPageEntry (page : D.Obj) :
    (Bimodule.tensorObj ((Bimodule.diagonal P).restrictTarget i)
      (Bimodule.ofFunctor j) (i.obj page) (j.obj page)).V :=
  (barPair ((Bimodule.ofFunctor j).right (j.obj page))
    (((Bimodule.diagonal P).restrictTarget i).left (i.obj page)) page).f
    (Q.id (j.obj page) ⊗ₜ P.id (i.obj page))

/-- The regular generator is carried to the empty-page entry as a dg chain.
The unit of the collar placement is read at `place.obj unit`, which is the
specified empty page in the marked geometry (X l.6862–6866). -/
theorem regularCapEntry_vacuum (unit : L.Obj) :
    ((regularCapEntry place i j).app (i.obj (place.obj unit)) (j.obj (place.obj unit))).f
      (regularVacuum place i j unit) = emptyPageEntry i j (place.obj unit) :=
  Bimodule.restrictedTensorComparison_pair place
    ((Bimodule.diagonal P).restrictTarget i) (Bimodule.ofFunctor j)
    (i.obj (place.obj unit)) (j.obj (place.obj unit)) unit
    (Q.id (j.obj (place.obj unit))) (P.id (i.obj (place.obj unit)))

end ExoticS4.PageCalculation
