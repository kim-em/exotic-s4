/-
Composition across quantum degrees after reduction modulo T (F l.1196-1200).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Quantum

/-! # Reduced quantum composition

Homogeneous composition descends through the degree-aware T relation. This
module uses generic finite complexes as object codes and the actual reduced
Hom complexes. Thus every tangle complex constructed before specialization
has a canonical object; no lifting of arbitrary reduced differentials is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.GComplex.Hom

variable {k : Type} [CommRing k] {A B : GComplex k}

open Classical in
/-- Direct sums of chain maps act on each included summand. -/
theorem sumFamily_incl {ι : Type} {A B : ι → GComplex k}
    (F : ∀ i, GComplex.Hom (A i) (B i)) (i : ι) (x : (A i).V) :
    (sumFamily F).f (GComplex.sumIncl A i x) = GComplex.sumIncl B i ((F i).f x) := by
  change DirectSum.lmap (fun i => (F i).f)
    (DirectSum.lof k ι (fun i => (A i).V) i x) =
      DirectSum.lof k ι (fun i => (B i).V) i ((F i).f x)
  exact DirectSum.lmap_lof (fun i => (F i).f) i x

/-- Graded chain maps commute with homogeneous projections. -/
theorem proj_apply (F : GComplex.Hom A B) (p : ℤ × ℤ) (x : A.V) :
    F.f (A.proj p x) = B.proj p (F.f x) :=
  LinearMap.congr_fun
    (A.hom_ext (f := F.f.comp (A.proj p)) (g := (B.proj p).comp F.f) fun h q _x hx =>
      if hp : (h, q) = p then
        (congrArg F.f (A.proj_of_mem p (hp ▸ hx))).trans
          (B.proj_of_mem p (F.deg_le _ _ (hp ▸ hx))).symm
      else
        (congrArg F.f (A.proj_of_mem_ne hp hx)).trans
          ((map_zero F.f).trans (B.proj_of_mem_ne hp (F.deg_le h q hx)).symm)) x

/-- A surjective graded map is surjective on each homogeneous submodule. -/
theorem surjective_deg (F : GComplex.Hom A B) (hF : Function.Surjective F.f)
    (h q : ℤ) (x : B.V) (hx : x ∈ B.deg h q) :
    ∃ y ∈ A.deg h q, F.f y = x :=
  ⟨A.proj (h, q) (Classical.choose (hF x)), A.proj_mem (h, q) (Classical.choose (hF x)),
    (F.proj_apply _ _).trans ((congrArg (B.proj (h, q)) (Classical.choose_spec (hF x))).trans
      (B.proj_of_mem _ hx))⟩

end ExoticS4.GComplex.Hom

namespace ExoticS4.Gl2.Tangle

open CategoryTheory TensorProduct Web DirectSum

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R} {C : Type}

namespace FoamCat

/-- The T relation is preserved in the first homogeneous argument. -/
theorem compQ_rel_left {X Y Z : FoamCat P k C} (q r : ℤ)
    (f f' : X ⟶ shiftObj Y q) (g : Y ⟶ shiftObj Z r) (hf : teeRel f f') :
    teeRel (compQ q r f g) (compQ q r f' g) := by
  obtain ⟨M, hM, heq⟩ := mem_teeFoamSub.1 hf
  refine mem_teeFoamSub.2 ⟨M ⬝ g.val, (hM.comp g.property).of_eq (by dsimp [shiftObj]; ring), ?_⟩
  simpa only [compQ_val, Matrix.smul_mul, Matrix.sub_mul] using
    congrArg (fun N => N ⬝ g.val) heq

/-- The T relation is preserved in the second homogeneous argument. -/
theorem compQ_rel_right {X Y Z : FoamCat P k C} (q r : ℤ)
    (f : X ⟶ shiftObj Y q) (g g' : Y ⟶ shiftObj Z r) (hg : teeRel g g') :
    teeRel (compQ q r f g) (compQ q r f g') := by
  obtain ⟨M, hM, heq⟩ := mem_teeFoamSub.1 hg
  refine mem_teeFoamSub.2 ⟨f.val ⬝ M, (f.property.comp hM).of_eq (by dsimp [shiftObj]; ring), ?_⟩
  simpa only [compQ_val, Matrix.mul_smul, Matrix.mul_sub] using
    congrArg (fun N => f.val ⬝ N) heq

end FoamCat

namespace FoamCat₀

/-- Actual composition of reduced quantum-homogeneous arrows. -/
def compQ {X Y Z : FoamCat P k C} (q r : ℤ) :
    ((reduce P k C).obj X ⟶ (reduce P k C).obj (FoamCat.shiftObj Y q)) →
      ((reduce P k C).obj Y ⟶ (reduce P k C).obj (FoamCat.shiftObj Z r)) →
        ((reduce P k C).obj X ⟶ (reduce P k C).obj (FoamCat.shiftObj Z (q + r))) :=
  Quot.map₂ (FoamCat.compQ q r)
    (fun f g g' hg => HomRel.CompClosure.of
      (FoamCat.compQ_rel_right q r f g g' ((HomRel.compClosure_iff_self _ _ _).1 hg)))
    (fun f f' g hf => HomRel.CompClosure.of
      (FoamCat.compQ_rel_left q r f f' g ((HomRel.compClosure_iff_self _ _ _).1 hf)))

/-- Reduction commutes with homogeneous composition. -/
theorem compQ_reduce {X Y Z : FoamCat P k C} (q r : ℤ)
    (f : X ⟶ FoamCat.shiftObj Y q) (g : Y ⟶ FoamCat.shiftObj Z r) :
    compQ q r ((reduce P k C).map f) ((reduce P k C).map g) =
      (reduce P k C).map (FoamCat.compQ q r f g) := rfl

/-- Reduced homogeneous composition is bilinear. -/
def compQL (X Y Z : FoamCat P k C) (q r : ℤ) :
    ((reduce P k C).obj X ⟶ (reduce P k C).obj (FoamCat.shiftObj Y q)) →ₗ[k]
      ((reduce P k C).obj Y ⟶ (reduce P k C).obj (FoamCat.shiftObj Z r)) →ₗ[k]
        ((reduce P k C).obj X ⟶ (reduce P k C).obj (FoamCat.shiftObj Z (q + r))) :=
  LinearMap.mk₂ k (compQ q r)
    (fun f f' g => Quot.inductionOn f fun f => Quot.inductionOn f' fun f' =>
      Quot.inductionOn g fun g => congrArg (reduce P k C).map
        (congrArg (fun F => F g) ((FoamCat.compQL X Y Z q r).map_add f f')))
    (fun a f g => Quot.inductionOn f fun f => Quot.inductionOn g fun g =>
      congrArg (reduce P k C).map
        (congrArg (fun F => F g) ((FoamCat.compQL X Y Z q r).map_smul a f)))
    (fun f g g' => Quot.inductionOn f fun f => Quot.inductionOn g fun g =>
      Quot.inductionOn g' fun g' => congrArg (reduce P k C).map
        ((FoamCat.compQL X Y Z q r f).map_add g g'))
    (fun a f g => Quot.inductionOn f fun f => Quot.inductionOn g fun g =>
      congrArg (reduce P k C).map ((FoamCat.compQL X Y Z q r f).map_smul a g))

end FoamCat₀

namespace FoamCat.Reduced

/-- Full Hom complex after specializing the actual input complexes. -/
abbrev homComplex (K L : Cx (FoamCat P k C)) : GComplex k :=
  FoamCat₀.homComplex (FoamCat₀.reduceCx.obj K) (FoamCat₀.reduceCx.obj L)

/-- Quantum summand after specialization. -/
abbrev homComplexQ (K L : Cx (FoamCat P k C)) (q : ℤ) : GComplex k :=
  FoamCat₀.homComplexQ (FoamCat₀.reduceCx.obj K) (FoamCat₀.reduceCx.obj L) q

/-- Quantum inclusion after specialization. -/
abbrev homIncl (K L : Cx (FoamCat P k C)) (q : ℤ) :
    (homComplexQ K L q).V →ₗ[k] (homComplex K L).V :=
  FoamCat₀.homIncl _ _ q

/-- Reduction on a quantum summand. -/
abbrev reduceQ (K L : Cx (FoamCat P k C)) (q : ℤ) := FoamCat₀.reduceHomComplexQ K L q

/-- Reduction on full bigraded Hom complexes. -/
abbrev reduceHom (K L : Cx (FoamCat P k C)) := FoamCat₀.reduceHomComplex K L

/-- Composition of reduced homogeneous matrices. -/
def matrixCompQ (K L N : Cx (FoamCat P k C)) (q r : ℤ) :
    (homComplexQ K L q).V →ₗ[k] (homComplexQ L N r).V →ₗ[k] (homComplexQ K N (q + r)).V :=
  LinearMap.mk₂ k (fun f g i j => ∑ t, FoamCat₀.compQL _ _ _ q r (f i t) (g t j))
    (fun f f' g => funext fun i => funext fun j =>
      show (∑ t, FoamCat₀.compQL _ _ _ q r (f i t + f' i t) (g t j)) =
        (∑ t, FoamCat₀.compQL _ _ _ q r (f i t) (g t j)) +
          (∑ t, FoamCat₀.compQL _ _ _ q r (f' i t) (g t j)) from by
        simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib])
    (fun a f g => funext fun i => funext fun j =>
      show (∑ t, FoamCat₀.compQL _ _ _ q r (a • f i t) (g t j)) =
        a • (∑ t, FoamCat₀.compQL _ _ _ q r (f i t) (g t j)) from by
        simp only [map_smul, LinearMap.smul_apply, Finset.smul_sum])
    (fun f g g' => funext fun i => funext fun j =>
      show (∑ t, FoamCat₀.compQL _ _ _ q r (f i t) (g t j + g' t j)) =
        (∑ t, FoamCat₀.compQL _ _ _ q r (f i t) (g t j)) +
          (∑ t, FoamCat₀.compQL _ _ _ q r (f i t) (g' t j)) from by
        simp only [map_add, Finset.sum_add_distrib])
    (fun a f g => funext fun i => funext fun j =>
      show (∑ t, FoamCat₀.compQL _ _ _ q r (f i t) (a • g t j)) =
        a • (∑ t, FoamCat₀.compQL _ _ _ q r (f i t) (g t j)) from by
        simp only [map_smul, Finset.smul_sum])

/-- Reduction commutes with composition of homogeneous matrices. -/
theorem matrixCompQ_reduce (K L N : Cx (FoamCat P k C)) (q r : ℤ)
    (f : (FoamCat.homComplexQ K L q).V) (g : (FoamCat.homComplexQ L N r).V) :
    (reduceQ K N (q + r)).f (FoamCat.matrixCompQ K L N q r f g) =
      matrixCompQ K L N q r ((reduceQ K L q).f f) ((reduceQ L N r).f g) :=
  funext fun i => funext fun j =>
    map_sum ((FoamCat₀.reduce P k C).mapLinearMap k)
      (fun t => FoamCat.compQL _ _ _ q r (f i t) (g t j)) _

open Classical in
/-- Every reduced homogeneous matrix has a generic representative. -/
theorem reduceQ_surjective (K L : Cx (FoamCat P k C)) (q : ℤ) :
    Function.Surjective (reduceQ K L q).f :=
  fun f => ⟨fun i j => Classical.choose ((FoamCat₀.reduce P k C).map_surjective (f i j)),
    funext fun i => funext fun j => Classical.choose_spec
      ((FoamCat₀.reduce P k C).map_surjective (f i j))⟩

/-- Reduction is surjective on full Hom complexes. -/
theorem reduceHom_surjective (K L : Cx (FoamCat P k C)) :
    Function.Surjective (reduceHom K L).f :=
  (DirectSum.lmap_surjective (fun q => (reduceQ K L q).f)).2 (reduceQ_surjective K L)

open Classical in
/-- Reduction on an included quantum summand. -/
theorem reduceHom_incl (K L : Cx (FoamCat P k C)) (q : ℤ)
    (f : (FoamCat.homComplexQ K L q).V) :
    (reduceHom K L).f (FoamCat.homIncl K L q f) = homIncl K L q ((reduceQ K L q).f f) :=
  GComplex.Hom.sumFamily_incl (FoamCat₀.reduceHomComplexQ K L) q f

open Classical in
/-- Composition on full reduced Hom complexes. -/
def homCompL (K L N : Cx (FoamCat P k C)) :
    (homComplex L N).V →ₗ[k] (homComplex K L).V →ₗ[k] (homComplex K N).V :=
  (QuantumSum.bilinear (fun q => (homComplexQ K L q).V)
    (fun r => (homComplexQ L N r).V) fun q r =>
      (matrixCompQ K L N q r).compr₂ (homIncl K N (q + r))).flip

/-- Computation of reduced composition on quantum summands. -/
theorem homCompL_incl (K L N : Cx (FoamCat P k C)) (q r : ℤ)
    (f : (homComplexQ K L q).V) (g : (homComplexQ L N r).V) :
    homCompL K L N (homIncl L N r g) (homIncl K L q f) =
      homIncl K N (q + r) (matrixCompQ K L N q r f g) :=
  QuantumSum.bilinear_lof _ _ (fun q r =>
    (matrixCompQ K L N q r).compr₂ (homIncl K N (q + r))) q r f g

/-- Specialization preserves the full composition. -/
theorem homCompL_reduce (K L N : Cx (FoamCat P k C))
    (g : (FoamCat.homComplex L N).V) (f : (FoamCat.homComplex K L).V) :
    (reduceHom K N).f (FoamCat.homCompL K L N g f) =
      homCompL K L N ((reduceHom L N).f g) ((reduceHom K L).f f) := by
  have H : (FoamCat.homCompL K L N).compr₂ (reduceHom K N).f =
      (homCompL K L N).compl₁₂ (reduceHom L N).f (reduceHom K L).f :=
    QuantumSum.bilinear_ext _ _ fun r q g f =>
      show (reduceHom K N).f
          (FoamCat.homCompL K L N (FoamCat.homIncl L N r g) (FoamCat.homIncl K L q f)) =
        homCompL K L N ((reduceHom L N).f (FoamCat.homIncl L N r g))
          ((reduceHom K L).f (FoamCat.homIncl K L q f)) from by
        simp only [FoamCat.homCompL_incl, reduceHom_incl, homCompL_incl, matrixCompQ_reduce]
  exact LinearMap.congr_fun (LinearMap.congr_fun H g) f

/-- The Leibniz rule after specializing the foam complexes. -/
theorem homCompL_d (K L N : Cx (FoamCat P k C))
    (g : (homComplex L N).V) (f : (homComplex K L).V) :
    (homComplex K N).d (homCompL K L N g f) =
      homCompL K L N ((homComplex L N).d g) f +
        homCompL K L N ((homComplex L N).sgn g) ((homComplex K L).d f) := by
  obtain ⟨g, rfl⟩ := reduceHom_surjective L N g
  obtain ⟨f, rfl⟩ := reduceHom_surjective K L f
  rw [← homCompL_reduce, ← (reduceHom K N).comm_apply,
    ← (reduceHom L N).comm_apply, ← (reduceHom L N).sgn_apply,
    ← (reduceHom K L).comm_apply, ← homCompL_reduce, ← homCompL_reduce, ← map_add]
  exact congrArg (reduceHom K N).f (FoamCat.homCompL_d K L N g f)

/-- Composition after specialization preserves the bigrading. -/
theorem homCompL_mem (K L N : Cx (FoamCat P k C)) (h q a b : ℤ)
    (g : (homComplex L N).V) (f : (homComplex K L).V)
    (hg : g ∈ (homComplex L N).deg a b) (hf : f ∈ (homComplex K L).deg (h - a) (q - b)) :
    homCompL K L N g f ∈ (homComplex K N).deg h q := by
  obtain ⟨g, hg', rfl⟩ := (reduceHom L N).surjective_deg (reduceHom_surjective L N) a b g hg
  obtain ⟨f, hf', rfl⟩ :=
    (reduceHom K L).surjective_deg (reduceHom_surjective K L) (h - a) (q - b) f hf
  rw [← homCompL_reduce]
  exact (reduceHom K N).deg_le h q (FoamCat.homCompL_mem K L N h q a b g f hg' hf')

/-- Full reduced composition as a bigraded chain map. -/
def homComp (K L N : Cx (FoamCat P k C)) :
    GComplex.Hom ((homComplex L N).tensor (homComplex K L)) (homComplex K N) where
  f := TensorProduct.lift (homCompL K L N)
  comm := TensorProduct.ext' fun g f => by
    change (TensorProduct.lift (homCompL K L N))
      (((homComplex L N).d g ⊗ₜ[k] f) +
        ((homComplex L N).sgn g ⊗ₜ[k] (homComplex K L).d f)) =
      (homComplex K N).d (homCompL K L N g f)
    rw [map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul, ← homCompL_d]
  deg_le h q := GComplex.tensorDeg_le _ _ fun a b g f hg hf => homCompL_mem K L N h q a b g f hg hf

/-- The identity in the reduced full Hom complex. -/
def homId (K : Cx (FoamCat P k C)) : (homComplex K K).V :=
  (reduceHom K K).f (FoamCat.homId K)

/-- The reduced identity has bidegree (0,0). -/
theorem homId_deg (K : Cx (FoamCat P k C)) : homId K ∈ (homComplex K K).deg 0 0 :=
  (reduceHom K K).deg_le 0 0 (FoamCat.homId_deg K)

/-- The reduced identity is closed. -/
theorem homId_closed (K : Cx (FoamCat P k C)) : (homComplex K K).d (homId K) = 0 :=
  ((reduceHom K K).comm_apply _).symm.trans
    ((congrArg (reduceHom K K).f (FoamCat.homId_closed K)).trans (map_zero _))

/-- The target identity acts on reduced quantum sums. -/
theorem homId_comp (K L : Cx (FoamCat P k C)) (f : (homComplex K L).V) :
    homCompL K L L (homId L) f = f := by
  obtain ⟨f, rfl⟩ := reduceHom_surjective K L f
  exact (homCompL_reduce K L L (FoamCat.homId L) f).symm.trans
    (congrArg (reduceHom K L).f (FoamCat.homId_comp K L f))

/-- The source identity acts on reduced quantum sums. -/
theorem homComp_id (K L : Cx (FoamCat P k C)) (f : (homComplex K L).V) :
    homCompL K K L f (homId K) = f := by
  obtain ⟨f, rfl⟩ := reduceHom_surjective K L f
  exact (homCompL_reduce K K L f (FoamCat.homId K)).symm.trans
    (congrArg (reduceHom K L).f (FoamCat.homComp_id K L f))

/-- Associativity of the actual reduced composition. -/
theorem homCompL_assoc (K L N O : Cx (FoamCat P k C))
    (f : (homComplex K L).V) (g : (homComplex L N).V) (h : (homComplex N O).V) :
    homCompL K L O (homCompL L N O h g) f = homCompL K N O h (homCompL K L N g f) := by
  obtain ⟨f, rfl⟩ := reduceHom_surjective K L f
  obtain ⟨g, rfl⟩ := reduceHom_surjective L N g
  obtain ⟨h, rfl⟩ := reduceHom_surjective N O h
  rw [← homCompL_reduce, ← homCompL_reduce, ← homCompL_reduce, ← homCompL_reduce]
  exact congrArg (reduceHom K O).f (FoamCat.homCompL_assoc K L N O f g h)

/-- The full reduced dg category on a small family of generic foam complexes.
Its Hom complexes are the actual degree-aware specialization, in every bidegree. -/
def dgCatOn {I : Type} (F : I → Cx (FoamCat P k C)) : DGCat k where
  Obj := I
  Hom a b := homComplex (F a) (F b)
  comp a b c := homComp (F a) (F b) (F c)
  id a := homId (F a)
  id_deg a := homId_deg (F a)
  id_closed a := homId_closed (F a)
  id_comp a b f := homId_comp (F a) (F b) f
  comp_id a b f := homComp_id (F a) (F b) f
  assoc a b c e f g h := homCompL_assoc (F a) (F b) (F c) (F e) f g h

/-- A canonical small dg category with full reduced foam Homs.
Object codes retain a generic differential so all constructed tangle complexes
specialize canonically; no arbitrary lifting of reduced complexes is asserted. -/
def finDGCat (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] (C : Type) : DGCat k :=
  dgCatOn fun K : Cx.FinModel (FoamCat.finCategory P k C) =>
    (Cx.map (inducedFunctor _)).obj K.toCx

end FoamCat.Reduced

end ExoticS4.Gl2.Tangle
