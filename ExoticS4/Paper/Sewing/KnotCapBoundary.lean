module

public import ExoticS4.Paper.Sewing.KnotCapPairing
public import ExoticS4.Lib.Strict.BarCompose

/-!
# Boundary descent for a strict compression presentation

For a gluing in the pre-handle presentation, a degree-preserving pairing of
the two kernel coefficients descends when the two absorbed faces agree and
the remaining boundary actions are respected (F l.554–576, 692–713,
X l.3244–3272, 3613–3619). The chain-level construction retains the
contravariant torus and the covariant splitting-surface arguments.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Sewing

open DGCat Strict TensorProduct

variable {k : Type} [CommRing k] {J : DGCat k}

section Bar

variable {M : J.RightModule} {L : J.LeftModule} {Z : GComplex k}
  (read : ∀ j, GComplex.Hom ((M.obj j).tensor (L.obj j)) Z)

open Classical in
private def readZero : (barLayer M L 0).V →ₗ[k] Z.V :=
  DirectSum.toModule k J.Obj _ fun j => (read j).f

open Classical in
private theorem readZero_gen (j : J.Obj) (m : (M.obj j).V) (x : (L.obj j).V) :
    readZero read (layerGen M L.obj j m x) = (read j).f (m ⊗ₜ[k] x) :=
  DirectSum.toModule_lof _ _ _

private def readLayer : (n : ℕ) → (barLayer M L n).V →ₗ[k] Z.V
  | 0 => readZero read
  | _ + 1 => 0

open Classical in
private def readBar : (barTensor M L).V →ₗ[k] Z.V :=
  DirectSum.toModule k ℕ _ (readLayer read)

open Classical in
private theorem readBar_incl (n : ℕ) (x : (barLayer M L n).V) :
    readBar read (barLayerIncl M L n x) = readLayer read n x :=
  DirectSum.toModule_lof _ _ _

private def descendBar
    (balance : ∀ i j (m : (M.obj j).V) (f : (J.Hom i j).V) (x : (L.obj i).V),
      (read i).f (M.actR i j m f ⊗ₜ[k] x) = (read j).f (m ⊗ₜ[k] L.actL i j f x)) :
    GComplex.Hom (barTensor M L) Z where
  f := readBar read
  comm := by
    refine barTensor_ext fun n x => ?_
    rcases n with _ | _ | n
    · simp only [LinearMap.comp_apply, barTensor_d_layerIncl_zero, readBar_incl, readLayer]
      suffices h : readZero read ∘ₗ (layerW M L.obj).d = Z.d ∘ₗ readZero read from
        LinearMap.congr_fun h x
      refine layerW_ext fun j m y => ?_
      change readZero read ((layerW M L.obj).d (layerGen M L.obj j m y)) =
        Z.d (readZero read (layerGen M L.obj j m y))
      erw [layerW_d_gen M L.obj j m y, map_add, readZero_gen, readZero_gen, readZero_gen,
        ← (read j).comm_apply, GComplex.tensor_d_tmul, map_add]
    · simp only [LinearMap.comp_apply, barTensor_d_layerIncl_succ, map_add, readBar_incl,
        readLayer, LinearMap.zero_apply, zero_add, map_zero]
      suffices h : readZero read ∘ₗ barOuterW M L.obj (barFaceZero L) = 0 from
        LinearMap.congr_fun h x
      refine layerW_ext₂ fun j i m f y => ?_
      change readZero read (barOuterW M L.obj (barFaceZero L)
        (layerGen M (barStep J L.obj) j m (barGen J L.obj j i f y))) = 0
      erw [barOuterW_gen M L.obj (barFaceZero L), barFaceZero_gen, barActRightL_gen,
        map_sub, readZero_gen, readZero_gen, balance, sub_self]
    · simp only [LinearMap.comp_apply, barTensor_d_layerIncl_succ, map_add, readBar_incl,
        readLayer, LinearMap.zero_apply, add_zero, map_zero]
  deg_le := fun h q x hx => by
    refine barTensor_deg_le (S := (Z.deg h q).comap (readBar read)) (fun n y hy => ?_) hx
    rw [Submodule.mem_comap, readBar_incl]
    cases n with
    | zero =>
      refine layerW_deg_le (S := (Z.deg h q).comap (readZero read))
        (fun j hm qm m z hm' hz' => ?_) hy
      change readZero read (layerGen M L.obj j m z) ∈ Z.deg h q
      rw [readZero_gen]
      exact (read j).deg_le _ _ (GComplex.tmul_mem_tensorDeg _ _ hm' hz' (by omega) (by omega))
    | succ n => exact zero_mem _

end Bar

variable {T S : DGCat k} {P : Bimodule T J} {Q : Bimodule J S} {R : Bimodule T S}

/-- A strict reading of the length-zero boundary diagram. The foot sector is
the common index of the two input coefficients. Its signed absorption
relation uses both appending actions, even for a nonclosed middle arrow
(F l.554–576, 692–713, X l.3613–3619). -/
structure CompressionBoundaryReading (P : Bimodule T J) (Q : Bimodule J S)
    (R : Bimodule T S) where
  /-- The evaluated pairing on the two coefficients at one foot index. -/
  read (a : T.Obj) (b : S.Obj) (j : J.Obj) :
    GComplex.Hom ((Q.obj j b).tensor (P.obj a j)) (R.obj a b)
  /-- Compare the two ways of absorbing the same middle collar arrow. -/
  balance (a : T.Obj) (b : S.Obj) (i j : J.Obj)
    (m : (Q.obj j b).V) (f : (J.Hom i j).V) (x : (P.obj a i).V) :
    (read a b i).f ((Q.right b).actR i j m f ⊗ₜ[k] x) =
      (read a b j).f (m ⊗ₜ[k] (P.left a).actL i j f x)
  /-- The torus argument retains its contravariant action. -/
  torus (a a' : T.Obj) (b : S.Obj) (j : J.Obj)
    (f : (T.Hom a a').V) (m : (Q.obj j b).V) (x : (P.obj a' j).V) :
    (read a b j).f (m ⊗ₜ[k] (P.right j).actR a a' x f) =
      (R.right b).actR a a' ((read a' b j).f (m ⊗ₜ[k] x)) f
  /-- The splitting-surface argument retains its covariant action. -/
  splitting (a : T.Obj) (b b' : S.Obj) (j : J.Obj)
    (f : (S.Hom b b').V) (m : (Q.obj j b).V) (x : (P.obj a j).V) :
    (read a b' j).f ((Q.left j).actL b b' f m ⊗ₜ[k] x) =
      (R.left a).actL b b' f ((read a b j).f (m ⊗ₜ[k] x))

namespace CompressionBoundaryReading

variable (E : CompressionBoundaryReading P Q R)

private def component (a : T.Obj) (b : S.Obj) :
    GComplex.Hom (barTensor (Q.right b) (P.left a)) (R.obj a b) :=
  descendBar (M := Q.right b) (L := P.left a) (E.read a b) (E.balance a b)

private theorem component_incl (a : T.Obj) (b : S.Obj) (n : ℕ)
    (x : (barLayer (Q.right b) (P.left a) n).V) :
    (E.component a b).f (barLayerIncl (Q.right b) (P.left a) n x) =
      readLayer (M := Q.right b) (L := P.left a) (E.read a b) n x :=
  readBar_incl (M := Q.right b) (L := P.left a) (E.read a b) n x

/-- The signed length-one relation gives a chain map on the full boundary bar,
natural in both exterior variables (X l.3613–3619, 3755–3763). -/
def descend : (P.tensor Q).Hom R where
  app a b := component E a b
  natural_right a a' b x f := by
    let append := fun j => ((P.right j).actR a a').flip f
    let left := (E.component a b).f ∘ₗ (P.barActR (Q.right b) a a').flip f
    let right := ((R.right b).actR a a').flip f ∘ₗ (E.component a' b).f
    have h : left = right := barTensor_ext fun n y => by
      change (E.component a b).f
          (P.barActR (Q.right b) a a' (barLayerIncl (Q.right b) (P.left a') n y) f) =
        (R.right b).actR a a'
          ((E.component a' b).f (barLayerIncl (Q.right b) (P.left a') n y)) f
      erw [P.barActR_apply, barMapV_incl, E.component_incl, E.component_incl]
      cases n with
      | zero =>
        let lower := readZero (M := Q.right b) (L := P.left a) (E.read a b)
        let upper := readZero (M := Q.right b) (L := P.left a') (E.read a' b)
        suffices h₀ : lower ∘ₗ mapLayerW false (Q.right b) append =
            ((R.right b).actR a a').flip f ∘ₗ upper from LinearMap.congr_fun h₀ y
        refine layerW_ext fun j m z => ?_
        change lower (mapLayerW false (Q.right b) append
          (layerGen (Q.right b) (P.left a').obj j m z)) =
          (R.right b).actR a a' (upper (layerGen (Q.right b) (P.left a').obj j m z)) f
        erw [mapLayerW_gen]
        change lower (layerGen (Q.right b) (P.left a).obj j m (append j z)) = _
        exact (readZero_gen (M := Q.right b) (L := P.left a) _ j m (append j z)).trans
          ((E.torus a a' b j f m z).trans
            (congrArg (fun w => (R.right b).actR a a' w f)
              (readZero_gen (M := Q.right b) (L := P.left a') _ j m z).symm))
      | succ n => simp only [readLayer, LinearMap.zero_apply, map_zero]
    change (E.component a b).f
      (TensorProduct.lift (P.barActR (Q.right b) a a') (x ⊗ₜ[k] f)) = _
    erw [TensorProduct.lift.tmul]
    exact LinearMap.congr_fun h x
  natural_left a b b' f x := by
    let append := fun j => (Q.left j).actL b b' f
    let left := (E.component a b').f ∘ₗ P.barActL Q a b b' f
    let right := (R.left a).actL b b' f ∘ₗ (E.component a b).f
    have h : left = right := barTensor_ext fun n y => by
      change (E.component a b').f
          (P.barActL Q a b b' f (barLayerIncl (Q.right b) (P.left a) n y)) =
        (R.left a).actL b b' f ((E.component a b).f (barLayerIncl (Q.right b) (P.left a) n y))
      erw [P.barActL_apply, barMapFirst_incl, E.component_incl, E.component_incl]
      cases n with
      | zero =>
        let lower := readZero (M := Q.right b) (L := P.left a) (E.read a b)
        let upper := readZero (M := Q.right b') (L := P.left a) (E.read a b')
        suffices h₀ : upper ∘ₗ mapFirstLayerW append (P.left a).obj =
            (R.left a).actL b b' f ∘ₗ lower from LinearMap.congr_fun h₀ y
        refine layerW_ext fun j m z => ?_
        change upper (mapFirstLayerW append (P.left a).obj
          (layerGen (Q.right b) (P.left a).obj j m z)) =
          (R.left a).actL b b' f (lower (layerGen (Q.right b) (P.left a).obj j m z))
        erw [mapFirstLayerW_gen, readZero_gen, readZero_gen]
        exact E.splitting a b b' j f m z
      | succ n => simp only [readLayer, LinearMap.zero_apply, map_zero]
    change (E.component a b').f
      (TensorProduct.lift (P.barActL Q a b b') (f ⊗ₜ[k] x)) = _
    erw [TensorProduct.lift.tmul]
    exact LinearMap.congr_fun h x

/-- Read back the marked coefficient at its specified foot index before
pairing with the fixed positive handlebody (X l.3755–3763). -/
theorem descend_pair (a : T.Obj) (b : S.Obj) (j : J.Obj)
    (m : (Q.obj j b).V) (x : (P.obj a j).V) :
    (E.descend.app a b).f ((barPair (Q.right b) (P.left a) j).f (m ⊗ₜ[k] x)) =
      (E.read a b j).f (m ⊗ₜ[k] x) :=
  (E.component_incl a b 0 _).trans
    (readZero_gen (M := Q.right b) (L := P.left a) _ j m x)

/-- The product part of a compression presentation uses the two actual Hom
actions and composition followed by evaluation (X l.3613–3619). -/
@[expose] def product {D : DGCat k} (F : DGFunctor J D) :
    CompressionBoundaryReading (Bimodule.diagonal J) (Bimodule.diagonal J)
      ((Bimodule.ofFunctor F).restrictTarget F) where
  read a b j := (F.map a b).comp (J.comp a j b)
  balance a b i j m f x :=
    congrArg (F.map a b).f (J.compL_assoc a i j b x f m)
  torus a a' b j f m x :=
    (congrArg (F.map a b).f (J.compL_assoc a a' j b f x m).symm).trans
      (F.map_comp a a' b f (J.compL a' j b m x))
  splitting a b b' j f m x :=
    (congrArg (F.map a b').f (J.compL_assoc a j b b' x m f)).trans
      (F.map_comp a b b' (J.compL a j b m x) f)

set_option backward.isDefEq.respectTransparency false in
/-- Compose two kernel maps into Hom coefficients at a common evaluated
collar. Naturality of the two maps gives the appending balance
(X l.3613–3619, F l.692–713). -/
def ofHom {D : DGCat k} (G : DGFunctor T D) (H : DGFunctor J D) (F : DGFunctor S D)
    (p : P.Hom ((Bimodule.ofFunctor G).restrictTarget H))
    (q : Q.Hom ((Bimodule.ofFunctor H).restrictTarget F)) :
    CompressionBoundaryReading P Q ((Bimodule.ofFunctor G).restrictTarget F) where
  read a b j := (D.comp (G.obj a) (H.obj j) (F.obj b)).comp
    ((q.app j b).tensorMap (p.app a j))
  balance a b i j m f x :=
    (congrArg (fun z => D.compL (G.obj a) (H.obj i) (F.obj b) z ((p.app a i).f x))
      ((q.right b).app_actR i j f m)).trans
      ((D.compL_assoc _ _ _ _ ((p.app a i).f x) ((H.map i j).f f) ((q.app j b).f m)).trans
        (congrArg (D.compL (G.obj a) (H.obj j) (F.obj b) ((q.app j b).f m))
          ((p.left a).app_actL i j f x).symm))
  torus a a' b j f m x :=
    (congrArg (D.compL (G.obj a) (H.obj j) (F.obj b) ((q.app j b).f m))
      ((p.right j).app_actR a a' f x)).trans
      (D.compL_assoc _ _ _ _ ((G.map a a').f f) ((p.app a' j).f x) ((q.app j b).f m)).symm
  splitting a b b' j f m x :=
    (congrArg (fun z => D.compL (G.obj a) (H.obj j) (F.obj b') z ((p.app a j).f x))
      ((q.left j).app_actL b b' f m)).trans
      (D.compL_assoc _ _ _ _ ((p.app a j).f x) ((q.app j b).f m) ((F.map b b').f f))

end CompressionBoundaryReading

/-- Use the descended boundary reading of the compression presentation as the
inner map, keeping the same splitting-surface evaluation for the positive cap
(X l.3755–3763). -/
def knotCapPairFromBoundary {D : DGCat k} (F : DGFunctor S D) (G : DGFunctor T D)
    (vac : D.Obj) {M : S.RightModule}
    (read : CompressionBoundaryReading P Q ((Bimodule.ofFunctor G).restrictTarget F))
    (positive : M.Hom (F.restrictRight (D.coyoneda vac))) :
    ((P.tensor Q).tensorRight M).Hom (G.restrictRight (D.coyoneda vac)) :=
  knotCapPair F G vac read.descend positive

/-- On a marked word represented at both cuts the two evaluations
compose at the literal splitting-surface index (X l.3758–3763). -/
theorem knotCapPairFromBoundary_pair {D : DGCat k} (F : DGFunctor S D) (G : DGFunctor T D)
    (vac : D.Obj) {M : S.RightModule}
    (read : CompressionBoundaryReading P Q ((Bimodule.ofFunctor G).restrictTarget F))
    (positive : M.Hom (F.restrictRight (D.coyoneda vac)))
    (a : T.Obj) (b : S.Obj) (j : J.Obj) (m : (M.obj b).V) (y : (Q.obj j b).V)
    (x : (P.obj a j).V) :
    let compression := (barPair (Q.right b) (P.left a) j).f (y ⊗ₜ[k] x)
    ((knotCapPairFromBoundary F G vac read positive).app a).f
        ((barPair M ((P.tensor Q).left a) b).f (m ⊗ₜ[k] compression)) =
      D.compL (G.obj a) (F.obj b) vac ((positive.app b).f m) ((read.read a b j).f (y ⊗ₜ[k] x)) :=
  (knotCapPairApp_pair F G vac read.descend positive a b m _).trans
    (congrArg (D.compL (G.obj a) (F.obj b) vac ((positive.app b).f m))
      (read.descend_pair a b j y x))

end ExoticS4.Sewing
