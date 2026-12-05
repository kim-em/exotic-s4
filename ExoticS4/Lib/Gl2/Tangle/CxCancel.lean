/-
Cancellation of a selected invertible differential entry (F l.val272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Local

/-!
# Cancelling an indexed pivot

The finite complement of two selected indices supplies the raw splitting for
`Cx.SplitPivot`. This adapter makes the general Gaussian theorem applicable to
concrete delooped cubes without assuming any chain-map or homotopy equations.
-/

@[expose] public noncomputable section
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe v u
namespace ExoticS4.Gl2.Tangle
namespace MatIndex
variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- A selected summand as a singleton matrix object. -/
def point (M : Mat_ A) (i : M.ι) : Mat_ A := (Mat_.embedding A).obj (M.X i)

/-- Include one summand using the corresponding row of the identity. -/
def pointIn (M : Mat_ A) (i : M.ι) : point M i ⟶ M := fun _ j => (𝟙 M) i j

/-- Project onto one summand using the corresponding column of the identity. -/
def pointOut (M : Mat_ A) (i : M.ι) : M ⟶ point M i := fun j _ => (𝟙 M) j i

open Classical in
/-- All summands other than the source and target of a selected pivot. -/
def complement (M : Mat_ A) (s t : M.ι) : Mat_ A :=
  ⟨{i : M.ι // i ≠ s ∧ i ≠ t}, fun i => M.X i.val⟩

/-- Raw inclusion of the complement. -/
def keepIn (M : Mat_ A) (s t : M.ι) : complement M s t ⟶ M :=
  fun i j => (𝟙 M) i.val j

/-- Raw projection onto the complement. -/
def keepOut (M : Mat_ A) (s t : M.ι) : M ⟶ complement M s t :=
  fun i j => (𝟙 M) i j.val

/-- A selected row extracts the corresponding entry of any matrix. -/
theorem pointIn_comp {M N : Mat_ A} (i : M.ι) (f : M ⟶ N)
    (a : (point M i).ι) (b : N.ι) : (pointIn M i ≫ f) a b = f i b := by
  exact congrArg (fun g : M ⟶ N => g i b) (Category.id_comp f)

/-- A selected column extracts the corresponding entry of any matrix. -/
theorem comp_pointOut {M N : Mat_ A} (f : M ⟶ N) (i : N.ι)
    (a : M.ι) (b : (point N i).ι) : (f ≫ pointOut N i) a b = f a i :=
  congrArg (fun g : M ⟶ N => g a i) (Category.comp_id f)

/-- Including the complement selects the surviving rows. -/
theorem keepIn_comp {M N : Mat_ A} (s t : M.ι) (f : M ⟶ N)
    (a : (complement M s t).ι) (b : N.ι) : (keepIn M s t ≫ f) a b = f a.val b :=
  congrArg (fun g : M ⟶ N => g a.val b) (Category.id_comp f)

/-- Projecting onto the complement selects the surviving columns. -/
theorem comp_keepOut {M N : Mat_ A} (f : M ⟶ N) (s t : N.ι)
    (a : M.ι) (b : (complement N s t).ι) : (f ≫ keepOut N s t) a b = f a b.val :=
  congrArg (fun g : M ⟶ N => g a b.val) (Category.comp_id f)

/-- The point inclusion and projection cancel exactly. -/
theorem pointIn_out (M : Mat_ A) (i : M.ι) :
    pointIn M i ≫ pointOut M i = 𝟙 (point M i) :=
  Mat_.hom_ext _ _ (fun a b =>
    (pointIn_comp i (pointOut M i) a b).trans (by
      simp [pointOut, point, Mat_.embedding, Mat_.id_apply, PUnit.ext a b]))

open Classical in
/-- The surviving inclusion and projection cancel exactly. -/
theorem keepIn_out (M : Mat_ A) (s t : M.ι) :
    keepIn M s t ≫ keepOut M s t = 𝟙 (complement M s t) :=
  Mat_.hom_ext _ _ (fun a b =>
    (keepIn_comp s t (keepOut M s t) a b).trans
      (if h : a = b then by cases h; simp [keepOut, complement]
       else (Mat_.id_apply_of_ne M a.val b.val (fun hv => h (Subtype.ext hv))).trans
         (Mat_.id_apply_of_ne (complement M s t) a b h).symm))

open Classical in
private theorem sum_subtype {I B : Type*} [Fintype I] [AddCommMonoid B]
    (p : I → Prop) [Fintype {i // p i}] (f : I → B) :
    (∑ i : {i // p i}, f i.val) = ∑ i, if p i then f i else 0 := by
  simpa [Finset.sum_filter] using
    (Finset.sum_subtype (Finset.univ.filter p) (fun _ => by simp) f).symm

open Classical in
/-- The complement projector is the identity away from the selected indices. -/
theorem keepOut_in_apply (M : Mat_ A) (s t a b : M.ι) :
    (keepOut M s t ≫ keepIn M s t) a b =
      if a ≠ s ∧ a ≠ t then (𝟙 M) a b else 0 := by
  change (∑ i : {i : M.ι // i ≠ s ∧ i ≠ t}, (𝟙 M) a i.val ≫ (𝟙 M) i.val b) = _
  rw [sum_subtype (fun i => i ≠ s ∧ i ≠ t) (fun i => (𝟙 M) a i ≫ (𝟙 M) i b)]
  exact (Finset.sum_eq_single a
    (fun i _ h => by simp [Mat_.id_apply_of_ne M a i h.symm])
    (by simp)).trans (by simp)

/-- The point projector is the corresponding rank-one matrix. -/
theorem pointOut_in_apply (M : Mat_ A) (i a b : M.ι) :
    (pointOut M i ≫ pointIn M i) a b = (𝟙 M) a i ≫ (𝟙 M) i b := by
  simp [Mat_.comp_apply, point, Mat_.embedding, pointOut, pointIn]

open Classical in
/-- The complement and the two distinct points resolve the identity. -/
theorem resolution (M : Mat_ A) (s t : M.ι) (hst : s ≠ t) :
    keepOut M s t ≫ keepIn M s t + pointOut M s ≫ pointIn M s +
      pointOut M t ≫ pointIn M t = 𝟙 M :=
  Mat_.hom_ext _ _ (fun a b => by
    simp only [Mat_.add_apply, keepOut_in_apply, pointOut_in_apply]
    rcases eq_or_ne a s with rfl | hs
    · simp [hst, Mat_.id_apply]
    · rcases eq_or_ne a t with rfl | ht
      all_goals simp_all [Mat_.id_apply])

/-- The surviving inclusion misses the target pivot summand. -/
theorem keepIn_pointOut (M : Mat_ A) (s t : M.ι) :
    keepIn M s t ≫ pointOut M t = 0 :=
  Mat_.hom_ext _ _ (fun a b => (keepIn_comp s t (pointOut M t) a b).trans
    (Mat_.id_apply_of_ne M a.val t a.property.2))

/-- The source pivot summand is killed by the surviving projection. -/
theorem pointIn_keepOut (M : Mat_ A) (s t : M.ι) :
    pointIn M s ≫ keepOut M s t = 0 :=
  Mat_.hom_ext _ _ (fun a b => (pointIn_comp s (keepOut M s t) a b).trans
    (Mat_.id_apply_of_ne M s b.val b.property.1.symm))

/-- Distinct point blocks are orthogonal. -/
theorem pointIn_pointOut (M : Mat_ A) (s t : M.ι) (hst : s ≠ t) :
    pointIn M s ≫ pointOut M t = 0 :=
  Mat_.hom_ext _ _ (fun a b => (pointIn_comp s (pointOut M t) a b).trans
    (Mat_.id_apply_of_ne M s t hst))

/-- A point inclusion retains the degree of its selected index. -/
theorem pointIn_deg (M : Mat_ A) (d : M.ι → ℤ) (i : M.ι) :
    IsHomog (fun _ => d i) d 0 (pointIn M i) :=
  fun _ j h => IsHomog.id i j h

/-- A point projection retains the degree of its selected index. -/
theorem pointOut_deg (M : Mat_ A) (d : M.ι → ℤ) (i : M.ι) :
    IsHomog d (fun _ => d i) 0 (pointOut M i) :=
  fun j _ h => IsHomog.id j i h

/-- The complement inclusion retains the original degrees. -/
theorem keepIn_deg (M : Mat_ A) (d : M.ι → ℤ) (s t : M.ι) :
    IsHomog (fun i : (complement M s t).ι => d i.val) d 0 (keepIn M s t) :=
  fun i j h => IsHomog.id i.val j h

/-- The complement projection retains the original degrees. -/
theorem keepOut_deg (M : Mat_ A) (d : M.ι → ℤ) (s t : M.ι) :
    IsHomog d (fun i : (complement M s t).ι => d i.val) 0 (keepOut M s t) :=
  fun i j h => IsHomog.id i j.val h

/-- Restriction to the surviving rows and columns extracts the original entries. -/
theorem keepIn_comp_keepOut (M : Mat_ A) (s t : M.ι) (f : M ⟶ M)
    (i j : (complement M s t).ι) :
    (keepIn M s t ≫ f ≫ keepOut M s t) i j = f i.val j.val :=
  (keepIn_comp s t (f ≫ keepOut M s t) i j).trans (comp_keepOut f s t i.val j)

/-- Restriction of a matrix to a surviving row and a selected column. -/
theorem keepIn_comp_pointOut (M : Mat_ A) (s t : M.ι) (f : M ⟶ M)
    (i : (complement M s t).ι) (b : (point M t).ι) :
    (keepIn M s t ≫ f ≫ pointOut M t) i b = f i.val t :=
  (keepIn_comp s t (f ≫ pointOut M t) i b).trans (comp_pointOut f t i.val b)

/-- Restriction of a matrix to a selected row and a surviving column. -/
theorem pointIn_comp_keepOut (M : Mat_ A) (s t : M.ι) (f : M ⟶ M)
    (a : (point M s).ι) (j : (complement M s t).ι) :
    (pointIn M s ≫ f ≫ keepOut M s t) a j = f s j.val :=
  (pointIn_comp s (f ≫ keepOut M s t) a j).trans (comp_keepOut f s t s j)

/-- Composition through two selected singleton blocks is ordinary composition in the category. -/
theorem throughPoint_apply {M U V : Mat_ A} (s t : M.ι) (e : M.X t ⟶ M.X s)
    (f : U ⟶ point M t) (g : point M s ⟶ V) (i : U.ι) (j : V.ι) :
    (f ≫ (Mat_.embedding A).map e ≫ g) i j =
      f i PUnit.unit ≫ e ≫ g PUnit.unit j := by
  simp [Mat_.comp_apply, point, Mat_.embedding]

open Classical in
omit [Category A] [Preadditive A] in
/-- Removing two distinct pivot indices removes exactly two summands. -/
theorem complement_card (M : Mat_ A) (s t : M.ι) (hst : s ≠ t) :
    Fintype.card (complement M s t).ι = Fintype.card M.ι - 2 :=
  (Fintype.card_of_subtype ((Finset.univ.erase s).erase t)
    (fun _ => by simp [and_comm])).trans (by
      simp [Finset.card_erase_of_mem, hst.symm, Nat.sub_sub])

end MatIndex
namespace Cx
variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- Cancel an actual invertible differential entry using its finite index complement.
The maps and homotopies are derived by `SplitPivot`, not required as input. -/
def entryPivot (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t)
    (he : K.d s t = e.hom) : SplitPivot K where
  S := MatIndex.point K.X s
  T := MatIndex.point K.X t
  M := MatIndex.complement K.X s t
  n := K.deg s
  deg i := K.deg i.val
  ιS := MatIndex.pointIn K.X s
  πS := MatIndex.pointOut K.X s
  ιT := MatIndex.pointIn K.X t
  πT := MatIndex.pointOut K.X t
  j := MatIndex.keepIn K.X s t
  q := MatIndex.keepOut K.X s t
  pivot := (Mat_.embedding A).mapIso e
  ιS_deg := MatIndex.pointIn_deg K.X K.deg s
  πS_deg := MatIndex.pointOut_deg K.X K.deg s
  ιT_deg := by simpa only [ht] using MatIndex.pointIn_deg K.X K.deg t
  πT_deg := by simpa only [ht] using MatIndex.pointOut_deg K.X K.deg t
  j_deg := MatIndex.keepIn_deg K.X K.deg s t
  q_deg := MatIndex.keepOut_deg K.X K.deg s t
  source_inverse := MatIndex.pointIn_out K.X s
  target_inverse := MatIndex.pointIn_out K.X t
  survivor_inverse := MatIndex.keepIn_out K.X s t
  resolution := MatIndex.resolution K.X s t hst
  survivor_target := MatIndex.keepIn_pointOut K.X s t
  source_survivor := MatIndex.pointIn_keepOut K.X s t
  source_target := MatIndex.pointIn_pointOut K.X s t hst
  pivot_eq := Mat_.hom_ext _ _ (fun a b =>
    (MatIndex.pointIn_comp s (K.d ≫ MatIndex.pointOut K.X t) a b).trans
      ((MatIndex.comp_pointOut K.d t s b).trans he))

/-- The entrywise Schur complement for an indexed pivot (F l.val272–1283). -/
theorem entryPivot_d (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t)
    (he : K.d s t = e.hom)
    (i j : (MatIndex.complement K.X s t).ι) :
    (entryPivot K s t hst ht e he).complex.d i j =
      K.d i.val j.val - K.d i.val t ≫ e.inv ≫ K.d s j.val := by
  rw [(entryPivot K s t hst ht e he).complex_d]
  change (MatIndex.keepIn K.X s t ≫ K.d ≫ MatIndex.keepOut K.X s t) i j -
    (MatIndex.keepIn K.X s t ≫ K.d ≫ MatIndex.pointOut K.X t ≫
      (Mat_.embedding A).map e.inv ≫ MatIndex.pointIn K.X s ≫ K.d ≫
        MatIndex.keepOut K.X s t) i j = _
  refine congrArg₂ (fun a b => a - b) (MatIndex.keepIn_comp_keepOut K.X s t K.d i j) ?_
  calc
    _ = ((MatIndex.keepIn K.X s t ≫ K.d ≫ MatIndex.pointOut K.X t) ≫
        (Mat_.embedding A).map e.inv ≫
          (MatIndex.pointIn K.X s ≫ K.d ≫ MatIndex.keepOut K.X s t)) i j := by
      simp only [Category.assoc]
    _ = _ := (MatIndex.throughPoint_apply s t e.inv
        (MatIndex.keepIn K.X s t ≫ K.d ≫ MatIndex.pointOut K.X t)
        (MatIndex.pointIn K.X s ≫ K.d ≫ MatIndex.keepOut K.X s t) i j).trans
      (congrArg₂ (fun a b => a ≫ e.inv ≫ b)
        (MatIndex.keepIn_comp_pointOut K.X s t K.d i PUnit.unit)
        (MatIndex.pointIn_comp_keepOut K.X s t K.d PUnit.unit j))

end Cx

end ExoticS4.Gl2.Tangle
