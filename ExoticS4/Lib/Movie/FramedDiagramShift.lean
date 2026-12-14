/- Normal framing corrections on a flat exterior (F l.1276–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.CxCoordinateIso
public import ExoticS4.Lib.Gl2.Tangle.Movie.CutStrand
public import ExoticS4.Lib.Gl2.Tangle.Movie.LinkHomology
public import ExoticS4.Lib.Movie.MorseModelEndpoints

/-!
# Residual quantum shifts on a composed diagram

The signed crossing complexes already contain the writhe normalization of every
crossing. An integer correction to the blackboard framing can be placed on the
flat exterior and moved to the whole complex by a chain isomorphism.
-/

public noncomputable section

namespace ExoticS4.Gl2.Tangle.Diagram

open CategoryTheory

variable {R k C E B : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

private theorem eqToHom_comp_val {A : Type} [Fintype A] [DecidableEq A]
    {W : Web B A} {s t : ℤ} {Z : FoamCat P k B}
    (h : (⟨A, W, s⟩ : FoamCat P k B) = ⟨A, W, t⟩)
    (f : (⟨A, W, t⟩ : FoamCat P k B) ⟶ Z) :
    (eqToHom h ≫ f).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.id_comp f)

private theorem comp_eqToHom_val {A : Type} [Fintype A] [DecidableEq A]
    {W : Web B A} {s t : ℤ} {Z : FoamCat P k B}
    (f : Z ⟶ (⟨A, W, s⟩ : FoamCat P k B))
    (h : (⟨A, W, s⟩ : FoamCat P k B) = ⟨A, W, t⟩) :
    (f ≫ eqToHom h).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.comp_id f)

/-- The two presentations of the shifted term have the same web and shift. -/
private theorem composeFlatOffsetTerm (θ : Equiv.Perm (C ⊕ E)) (f : B ↪ C ⊕ E)
    (D : Diagram P k C) (X : FoamCat P k E) (r : ℤ)
    (i : (compose θ f D (.flat (FoamCat.shiftObj X r))).complex.X.ι) :
    (compose θ f D (.flat (FoamCat.shiftObj X r))).complex.X.X i =
      ((FoamCat.shiftCx r).obj (compose θ f D (.flat X)).complex).X.X i :=
  congrArg (fun s => (⟨_, _, s⟩ : FoamCat P k B))
    (add_assoc (D.complex.X.X i.1).shift X.shift r).symm

set_option maxHeartbeats 1200000 in
-- The matrix comparison reduces the dependent tensor, regluing and closure objects.
set_option backward.isDefEq.respectTransparency false in
/-- Adding a stored quantum shift on a flat exterior implements the same
shift of the entire composed complex, including its differential (F l.1274–1283). -/
def composeFlatOffsetIso (θ : Equiv.Perm (C ⊕ E)) (f : B ↪ C ⊕ E)
    (D : Diagram P k C) (X : FoamCat P k E) (r : ℤ) :
    (compose θ f D (.flat (FoamCat.shiftObj X r))).complex ≅
      (FoamCat.shiftCx r).obj (compose θ f D (.flat X)).complex := by
  let Xr := FoamCat.shiftObj X r
  let K := (compose θ f D (.flat Xr)).complex
  let L := (FoamCat.shiftCx r).obj (compose θ f D (.flat X)).complex
  have he (i : K.X.ι) : K.X.X i = L.X.X i := composeFlatOffsetTerm θ f D X r i
  refine Cx.coordinateIso K L (Equiv.refl _) (fun i => eqToIso (he i)) (fun _ => rfl) ?_
  rintro ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
  apply FoamCat.hom_ext
  have hd : (K.d (i, ()) (j, ())).val = (L.d (i, ()) (j, ())).val := by
    dsimp only [K, L, FoamCat.shiftCx, compose, complex, Cx.map, Functor.mapMat_,
      Pairing.tensor, Pairing.matMap, FoamCat.shiftFunctor, FoamCat.shiftMap, FoamCat.reindex,
      FoamCat.reglue]
    simp only [Mat_.add_apply, Pairing.matMap, Mat_.id_apply_self,
      show (Cx.single Xr 0).d () () = 0 from rfl,
      show (Cx.single X 0).d () () = 0 from rfl, Pairing.map_zero_right, add_zero]
    rfl
  exact (comp_eqToHom_val (K.d (i, ()) (j, ())) (he (j, ()))).trans
    (hd.trans (eqToHom_comp_val (he (i, ())) (L.d (i, ()) (j, ()))).symm)

/-- Adding a stored quantum shift on a flat exterior implements the same
shift of the entire composed complex, including its differential (F l.1274–1283). -/
def composeFlatShiftIso (θ : Equiv.Perm (C ⊕ E)) (f : B ↪ C ⊕ E)
    (D : Diagram P k C) (X : FoamCat P k E) (r : ℤ) :
    (compose θ f D (.flat { X with shift := r })).complex ≅
      (FoamCat.shiftCx r).obj (compose θ f D (.flat { X with shift := 0 })).complex :=
  eqToIso (congrArg (fun n => (compose θ f D (.flat { X with shift := n })).complex)
    (zero_add r).symm) ≪≫ composeFlatOffsetIso θ f D { X with shift := 0 } r

/-- Planar composition of a chain map and a foam between flat exterior webs,
using the same port permutation and closure (F l.1195–1196, 1274–1283). -/
@[expose] def composeFlatMap (θ : Equiv.Perm (C ⊕ E)) (f : B ↪ C ⊕ E)
    {D D' : Diagram P k C} {X Y : FoamCat P k E}
    (u : D.complex ⟶ D'.complex) (v : X ⟶ Y) :
    (compose θ f D (.flat X)).complex ⟶ (compose θ f D' (.flat Y)).complex :=
  (Cx.map (FoamCat.reindex f)).map
    ((Cx.map (FoamCat.reglue θ)).map (FoamCat.tensor.tensorMap u (Cx.singleMap v 0)))

set_option maxHeartbeats 1200000 in
-- The comparison unfolds both dependent tensor matrices and the closure projection.
set_option backward.isDefEq.respectTransparency false in
/-- Moving a common exterior shift onto the composed cube commutes with
the actual chain maps, including the port permutation and closure
(F l.1195–1196, 1274–1283). -/
theorem composeFlatOffsetIso_naturality (θ : Equiv.Perm (C ⊕ E)) (f : B ↪ C ⊕ E)
    {D D' : Diagram P k C} {X Y : FoamCat P k E}
    (u : D.complex ⟶ D'.complex) (v : X ⟶ Y) (r : ℤ) :
    composeFlatMap θ f (D := D) (D' := D') u (FoamCat.shiftMap r v) ≫
        (composeFlatOffsetIso θ f D' Y r).hom =
      (composeFlatOffsetIso θ f D X r).hom ≫
        (FoamCat.shiftCx r).map (composeFlatMap θ f (D := D) (D' := D') u v) := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ (fun i j => ?_)
  simp only [Cx.comp_f, composeFlatOffsetIso, Cx.coordinateIso, MatIndex.coordinateHom_comp]
  have h := MatIndex.comp_coordinateHom
    (M := (compose θ f D' (.flat (FoamCat.shiftObj Y r))).complex.X)
    (N := ((FoamCat.shiftCx r).obj (compose θ f D' (.flat Y)).complex).X)
    (Equiv.refl _) (fun j => eqToIso (composeFlatOffsetTerm θ f D' Y r j))
    (composeFlatMap θ f (D := D) (D' := D') u (FoamCat.shiftMap r v)).f i j
  refine h.trans ?_
  apply FoamCat.hom_ext
  have hv : ((composeFlatMap θ f (D := D) (D' := D') u (FoamCat.shiftMap r v)).f i j).val =
      (((FoamCat.shiftCx r).map (composeFlatMap θ f (D := D) (D' := D') u v)).f i j).val := rfl
  exact (comp_eqToHom_val _ (composeFlatOffsetTerm θ f D' Y r j)).trans
    (hv.trans (eqToHom_comp_val (composeFlatOffsetTerm θ f D X r i) _).symm)

/-- Moving a subdivision across an exterior port commutes with normalization
after regluing and closure, for every smoothing of the other factor
(F l.1274–1283). -/
theorem composeFlatOffsetIso_moveSubdivisionAcrossCut
    (θ : Equiv.Perm (C ⊕ E)) (f : B ↪ C ⊕ E)
    (D : Diagram P k C) (X : FoamCat P k E) (c : E) (r : ℤ) :
    composeFlatMap θ f (D := D) (D' := D) (𝟙 D.complex)
        ((FoamCat.shiftObj X r).moveSubdivisionAcrossCut c).iso.hom ≫
        (composeFlatOffsetIso θ f D (X.cutStrand c true) r).hom =
      (composeFlatOffsetIso θ f D (X.cutStrand c false) r).hom ≫
        (FoamCat.shiftCx r).map
          (composeFlatMap θ f (D := D) (D' := D) (𝟙 D.complex)
            (X.moveSubdivisionAcrossCut c).iso.hom) :=
  (congrArg (fun v => composeFlatMap θ f (D := D) (D' := D) (𝟙 D.complex) v ≫
    (composeFlatOffsetIso θ f D (X.cutStrand c true) r).hom)
    (FoamCat.moveSubdivisionAcrossCut_shift X c r)).trans
    (composeFlatOffsetIso_naturality θ f (𝟙 D.complex) (X.moveSubdivisionAcrossCut c).iso.hom r)

end ExoticS4.Gl2.Tangle.Diagram

namespace ExoticS4.Movie
open CategoryTheory

open Gl2.Tangle

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R}

/-- The frozen birth has reduced Hom degree `-1 = -χ`. Its target is the
ordinary circle with stored shift `-1`, i.e. the object displayed as `q`
times that circle in F's convention (F l.1279). -/
theorem birth_quantumDegree :
    let K := (MorseModel.roundDiagram (P := P) (k := k) 0 0).diagram.complex
    let birth : Diagram.vacuum ⟶ (FoamCat.shiftCx (-1)).obj K :=
      (MorseModel.birth 0).map
    FoamCat.Reduced.shiftedChainClass (-1) birth ∈
      (FoamCat.Reduced.homComplex Diagram.vacuum K).Hdeg 0 (-1) :=
  FoamCat.Reduced.shiftedChainClass_mem _ _

/-- In the uncentered convention the positive framing curl survives in
homological degree zero with stored shift `+1`, displayed as `q⁻¹`
(F l.1280–1282). -/
theorem positiveCurl_storedQuantumShift :
    let K := Cx.single (MovieTool.BentMorse.bareCircle (P := P) (k := k)
      (MovieTool.BentMorse.curlShift true)) 0
    (K.deg (), (K.X.X ()).shift, -(K.X.X ()).shift) = (0, 1, -1) :=
  rfl

end ExoticS4.Movie
