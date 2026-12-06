/-
Composition of homogeneous foam arrows, in the grading of F l.1196-1200.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Small
public import ExoticS4.Lib.Gl2.Tangle.ForgetDegree

/-! # Composition across quantum degrees

The target of a quantum-q arrow is shifted by q. Composing such arrows
adds their quantum degrees. The constructions use the actual generated foam
lattice and its degree-aware quotient, without a matching normal form.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle

open CategoryTheory TensorProduct Web DirectSum

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R} {C : Type}

namespace QuantumSum

variable {ι κ : Type} (V : ι → Type) (W : κ → Type)
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {Z : Type} [AddCommGroup Z] [Module k Z]

open Classical in
/-- Extend a family of bilinear maps to direct sums in both variables. -/
def bilinear (F : ∀ i j, V i →ₗ[k] W j →ₗ[k] Z) :
    (⨁ i, V i) →ₗ[k] (⨁ j, W j) →ₗ[k] Z :=
  DirectSum.toModule k ι _ fun i =>
    (DirectSum.toModule k κ _ fun j => (F i j).flip).flip

open Classical in
/-- The bilinear extension agrees with the given maps on summands. -/
theorem bilinear_lof (F : ∀ i j, V i →ₗ[k] W j →ₗ[k] Z)
    (i : ι) (j : κ) (x : V i) (y : W j) :
    bilinear V W F (DirectSum.lof k ι V i x) (DirectSum.lof k κ W j y) = F i j x y := by
  simp only [bilinear, DirectSum.toModule_lof, LinearMap.flip_apply]

open Classical in
/-- Bilinear maps on direct sums agree if they agree on every pair of summands. -/
theorem bilinear_ext {F G : (⨁ i, V i) →ₗ[k] (⨁ j, W j) →ₗ[k] Z}
    (h : ∀ i j x y, F (DirectSum.lof k ι V i x) (DirectSum.lof k κ W j y) =
      G (DirectSum.lof k ι V i x) (DirectSum.lof k κ W j y)) : F = G :=
  DirectSum.linearMap_ext k fun i => LinearMap.ext fun x =>
    DirectSum.linearMap_ext k fun j => LinearMap.ext fun y => h i j x y

end QuantumSum

namespace FoamCat

/-- Compose homogeneous arrows, adding quantum degrees (F l.1200). -/
def compQ {X Y Z : FoamCat P k C} (q r : ℤ)
    (f : X ⟶ shiftObj Y q) (g : Y ⟶ shiftObj Z r) : X ⟶ shiftObj Z (q + r) :=
  ⟨f.val ⬝ g.val, (f.property.comp g.property).of_eq (by simp only [shiftObj]; ring)⟩

@[simp] theorem compQ_val {X Y Z : FoamCat P k C} (q r : ℤ)
    (f : X ⟶ shiftObj Y q) (g : Y ⟶ shiftObj Z r) :
    (compQ q r f g).val = f.val ⬝ g.val := rfl

/-- Homogeneous composition is bilinear. -/
def compQL (X Y Z : FoamCat P k C) (q r : ℤ) :
    (X ⟶ shiftObj Y q) →ₗ[k] (Y ⟶ shiftObj Z r) →ₗ[k] (X ⟶ shiftObj Z (q + r)) :=
  LinearMap.mk₂ k (compQ q r)
    (fun _ _ _ => Subtype.ext (Matrix.add_mul _ _ _))
    (fun _ _ _ => Subtype.ext (Matrix.smul_mul _ _ _))
    (fun _ _ _ => Subtype.ext (Matrix.mul_add _ _ _))
    (fun _ _ _ => Subtype.ext (Matrix.mul_smul _ _ _))

/-- Composition of quantum-homogeneous matrices of arbitrary homological degree. -/
def matrixCompQ (K L N : Cx (FoamCat P k C)) (q r : ℤ) :
    (K.X ⟶ ((shiftCx q).obj L).X) →ₗ[k]
      (L.X ⟶ ((shiftCx r).obj N).X) →ₗ[k]
        (K.X ⟶ ((shiftCx (q + r)).obj N).X) :=
  LinearMap.mk₂ k (fun f g i j => ∑ t, compQL _ _ _ q r (f i t) (g t j))
    (fun f f' g => funext fun i => funext fun j =>
      show (∑ t, compQL _ _ _ q r (f i t + f' i t) (g t j)) =
        (∑ t, compQL _ _ _ q r (f i t) (g t j)) +
          (∑ t, compQL _ _ _ q r (f' i t) (g t j)) from by
        simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib])
    (fun a f g => funext fun i => funext fun j =>
      show (∑ t, compQL _ _ _ q r (a • f i t) (g t j)) =
        a • (∑ t, compQL _ _ _ q r (f i t) (g t j)) from by
        simp only [map_smul, LinearMap.smul_apply, Finset.smul_sum])
    (fun f g g' => funext fun i => funext fun j =>
      show (∑ t, compQL _ _ _ q r (f i t) (g t j + g' t j)) =
        (∑ t, compQL _ _ _ q r (f i t) (g t j)) +
          (∑ t, compQL _ _ _ q r (f i t) (g' t j)) from by
        simp only [map_add, Finset.sum_add_distrib])
    (fun a f g => funext fun i => funext fun j =>
      show (∑ t, compQL _ _ _ q r (f i t) (a • g t j)) =
        a • (∑ t, compQL _ _ _ q r (f i t) (g t j)) from by
        simp only [map_smul, Finset.smul_sum])

/-- Matrix entries of homogeneous composition. -/
theorem matrixCompQ_apply_val (K L N : Cx (FoamCat P k C)) (q r : ℤ)
    (f : (homComplexQ K L q).V) (g : (homComplexQ L N r).V)
    (i : K.X.ι) (j : N.X.ι) :
    (matrixCompQ K L N q r f g i j).val = ∑ t, (f i t).val ⬝ (g t j).val :=
  map_sum (foamSub P k (K.X.X i).web (N.X.X j).web
    ((N.X.X j).shift + (q + r) - (K.X.X i).shift)).subtype
    (fun t => compQL _ _ _ q r (f i t) (g t j)) _

/-- Homogeneous matrix multiplication becomes ordinary matrix composition on erasure. -/
theorem matrixForget_compQ (K L N : Cx (FoamCat P k C)) (q r : ℤ)
    (f : (homComplexQ K L q).V) (g : (homComplexQ L N r).V) :
    matrixForget K N (q + r) (matrixCompQ K L N q r f g) =
      matrixForget K L q f ≫ matrixForget L N r g :=
  funext fun i => funext fun j => Subtype.ext (by
    simp only [matrixForget_apply_val, matrixCompQ_apply_val,
      Mat_.comp_apply, SupportedCat.sum_val, SupportedCat.comp_val]
    rfl)

/-- Quantum-homogeneous composition satisfies the commutator Leibniz rule. -/
theorem matrixCompQ_d (K L N : Cx (FoamCat P k C)) (q r : ℤ)
    (f : (homComplexQ K L q).V) (g : (homComplexQ L N r).V) :
    (homComplexQ K N (q + r)).d (matrixCompQ K L N q r f g) =
      matrixCompQ K L N q r f ((homComplexQ L N r).d g) +
        matrixCompQ K L N q r ((homComplexQ K L q).d f) ((homComplexQ L N r).sgn g) := by
  apply matrixForget_injective K N (q + r)
  simpa only [matrixForget_d, matrixForget_compQ, matrixForget_sign, map_add] using
    Cx.homDifferential_comp (forgetCx K) (forgetCx L) (forgetCx N)
      (matrixForget K L q f) (matrixForget L N r g)

/-- Erasure detects homological degree on each quantum summand. -/
theorem matrixForget_homog (K L : Cx (FoamCat P k C)) (q n : ℤ)
    (f : (homComplexQ K L q).V) :
    IsHomog (forgetCx K).deg (forgetCx L).deg n (matrixForget K L q f) ↔
      IsHomog K.deg ((shiftCx q).obj L).deg n f :=
  ⟨fun hf i j hij => hf i j (fun he => hij (Subtype.ext
      (congrArg (fun m : (forgetCx K).X.X i ⟶ (forgetCx L).X.X j => m.val) he))),
    Cx.isHomog_map forgetDegree⟩

/-- Homological degrees add under homogeneous quantum composition. -/
theorem matrixCompQ_homog (K L N : Cx (FoamCat P k C)) (q r a b : ℤ)
    (f : (homComplexQ K L q).V) (g : (homComplexQ L N r).V)
    (hf : IsHomog K.deg ((shiftCx q).obj L).deg a f)
    (hg : IsHomog L.deg ((shiftCx r).obj N).deg b g) :
    IsHomog K.deg ((shiftCx (q + r)).obj N).deg (a + b) (matrixCompQ K L N q r f g) :=
  (matrixForget_homog K N (q + r) (a + b) _).1
    ((matrixForget_compQ K L N q r f g).symm ▸
      ((matrixForget_homog K L q a f).2 hf).comp ((matrixForget_homog L N r b g).2 hg))

/-- A quantum summand is concentrated in its labelled quantum degree. -/
theorem homComplexQ_deg (K L : Cx (FoamCat P k C)) (q h t : ℤ) :
    (homComplexQ K L q).deg h t =
      if t = q then Cx.homPart (k := k) K ((shiftCx q).obj L) h else ⊥ := by
  simp only [homComplexQ, GComplex.qshift, Cx.homComplex₀, Cx.homBideg, sub_eq_zero]

/-- Included matrices with equal quantum labels can be compared after erasure. -/
theorem homIncl_congr (K L : Cx (FoamCat P k C)) {q r : ℤ} (hqr : q = r)
    (f : (homComplexQ K L q).V) (g : (homComplexQ K L r).V)
    (hfg : matrixForget K L q f = matrixForget K L r g) :
    homIncl K L q f = homIncl K L r g :=
  by
    subst r
    exact congrArg (homIncl K L q) (matrixForget_injective K L q hfg)

open Classical in
/-- Composition on the full direct sums, in the convention `g ⊗ f ↦ g ∘ f`. -/
def homCompL (K L N : Cx (FoamCat P k C)) :
    (homComplex L N).V →ₗ[k] (homComplex K L).V →ₗ[k] (homComplex K N).V :=
  (QuantumSum.bilinear (fun q => (homComplexQ K L q).V)
    (fun r => (homComplexQ L N r).V) fun q r =>
      (matrixCompQ K L N q r).compr₂ (homIncl K N (q + r))).flip

/-- Composition on two included quantum summands. -/
theorem homCompL_incl (K L N : Cx (FoamCat P k C)) (q r : ℤ)
    (f : (homComplexQ K L q).V) (g : (homComplexQ L N r).V) :
    homCompL K L N (homIncl L N r g) (homIncl K L q f) =
      homIncl K N (q + r) (matrixCompQ K L N q r f g) :=
  QuantumSum.bilinear_lof _ _ (fun q r =>
    (matrixCompQ K L N q r).compr₂ (homIncl K N (q + r))) q r f g

/-- Differential of an included quantum summand. -/
theorem hom_d_incl (K L : Cx (FoamCat P k C)) (q : ℤ) (f : (homComplexQ K L q).V) :
    (homComplex K L).d (homIncl K L q f) = homIncl K L q ((homComplexQ K L q).d f) :=
  GComplex.sum_d_incl (homComplexQ K L) q f

/-- Parity of an included quantum summand. -/
theorem hom_sign_incl (K L : Cx (FoamCat P k C)) (q : ℤ) (f : (homComplexQ K L q).V) :
    (homComplex K L).sgn (homIncl K L q f) = homIncl K L q ((homComplexQ K L q).sgn f) :=
  GComplex.sum_sgn_incl (homComplexQ K L) q f

/-- The full direct-sum composition satisfies the Leibniz rule. -/
theorem homCompL_d (K L N : Cx (FoamCat P k C))
    (g : (homComplex L N).V) (f : (homComplex K L).V) :
    (homComplex K N).d (homCompL K L N g f) =
      homCompL K L N ((homComplex L N).d g) f +
        homCompL K L N ((homComplex L N).sgn g) ((homComplex K L).d f) := by
  have H : (homCompL K L N).compr₂ (homComplex K N).d =
      (homCompL K L N).compl₁₂ (homComplex L N).d LinearMap.id +
        (homCompL K L N).compl₁₂ (homComplex L N).sgn (homComplex K L).d :=
    QuantumSum.bilinear_ext _ _ fun r q g f =>
      show (homComplex K N).d (homCompL K L N (homIncl L N r g) (homIncl K L q f)) =
        homCompL K L N ((homComplex L N).d (homIncl L N r g)) (homIncl K L q f) +
          homCompL K L N ((homComplex L N).sgn (homIncl L N r g))
            ((homComplex K L).d (homIncl K L q f)) from by
      simp only [homCompL_incl, hom_d_incl, hom_sign_incl, matrixCompQ_d, map_add]
  exact LinearMap.congr_fun (LinearMap.congr_fun H g) f

/-- Include a matrix of any specified homological degree. -/
theorem homIncl_homog (K L : Cx (FoamCat P k C)) (q h : ℤ)
    (f : (homComplexQ K L q).V) (hf : IsHomog K.deg ((shiftCx q).obj L).deg h f) :
    homIncl K L q f ∈ (homComplex K L).deg h q :=
  GComplex.sumIncl_mem (homComplexQ K L) q (by
    rw [homComplexQ_deg, ite_eq_left rfl]
    exact hf)

/-- To check a homogeneous submodule inclusion, only its labelled quantum summand matters. -/
theorem hom_deg_le (K L : Cx (FoamCat P k C)) (h q : ℤ)
    {S : Submodule k (homComplex K L).V}
    (hs : ∀ f : (homComplexQ K L q).V,
      IsHomog K.deg ((shiftCx q).obj L).deg h f → homIncl K L q f ∈ S) :
    (homComplex K L).deg h q ≤ S := by
  apply GComplex.sum_deg_le
  intro r f hf
  by_cases hr : r = q
  · subst r
    rw [homComplexQ_deg, ite_eq_left rfl] at hf
    exact hs f hf
  · have hf0 : f = 0 := by
      simpa only [homComplexQ_deg, ite_eq_right (Ne.symm hr), Submodule.mem_bot] using hf
    exact hf0 ▸ (show (homIncl K L r) 0 ∈ S from by simp only [map_zero, zero_mem])

/-- Composition of two homogeneous matrices has the sum bidegree. -/
theorem homCompL_incl_homog (K L N : Cx (FoamCat P k C)) (q r a b : ℤ)
    (f : (homComplexQ K L q).V) (g : (homComplexQ L N r).V)
    (hf : IsHomog K.deg ((shiftCx q).obj L).deg a f)
    (hg : IsHomog L.deg ((shiftCx r).obj N).deg b g) :
    homCompL K L N (homIncl L N r g) (homIncl K L q f) ∈
      (homComplex K N).deg (a + b) (q + r) :=
  (homCompL_incl K L N q r f g).symm ▸
    homIncl_homog K N (q + r) (a + b) _ (matrixCompQ_homog K L N q r a b f g hf hg)

/-- Composition respects the bigrading on the full direct sums. -/
theorem homCompL_mem (K L N : Cx (FoamCat P k C)) (h q a b : ℤ)
    (g : (homComplex L N).V) (f : (homComplex K L).V)
    (hg : g ∈ (homComplex L N).deg a b) (hf : f ∈ (homComplex K L).deg (h - a) (q - b)) :
    homCompL K L N g f ∈ (homComplex K N).deg h q :=
  hom_deg_le L N a b
    (S := ((homComplex K N).deg h q).comap ((homCompL K L N).flip f))
    (fun g hg => hom_deg_le K L (h - a) (q - b)
      (S := ((homComplex K N).deg h q).comap (homCompL K L N (homIncl L N b g)))
      (fun f hf => show homCompL K L N (homIncl L N b g) (homIncl K L (q - b) f) ∈
          (homComplex K N).deg h q from by
        simpa only [sub_add_cancel] using
          homCompL_incl_homog K L N (q - b) b (h - a) a f g hf hg) hf) hg

/-- Composition as a chain map from the tensor product of full Hom complexes. -/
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

/-- View a quantum-preserving matrix in the quantum-zero summand. -/
def matrixAtZero (K L : Cx (FoamCat P k C)) (f : K.X ⟶ L.X) : (homComplexQ K L 0).V :=
  fun i j => ⟨(f i j).val, (f i j).property.of_eq
    (congrArg (· - (K.X.X i).shift) (add_zero (L.X.X j).shift).symm)⟩

/-- Erasure commutes with viewing a matrix in the zero summand. -/
theorem matrixForget_atZero (K L : Cx (FoamCat P k C)) (f : K.X ⟶ L.X) :
    matrixForget K L 0 (matrixAtZero K L f) = Cx.matrixMap (k := k) forgetDegree K L f :=
  funext fun _ => funext fun _ => Subtype.ext rfl

/-- Identity matrix in the quantum-zero summand. -/
def homIdQ (K : Cx (FoamCat P k C)) : (homComplexQ K K 0).V := matrixAtZero K K (𝟙 K.X)

/-- The identity remains the ordinary identity after erasure. -/
theorem matrixForget_id (K : Cx (FoamCat P k C)) :
    matrixForget K K 0 (homIdQ K) = 𝟙 (forgetCx K).X :=
  (matrixForget_atZero K K _).trans (forgetDegree.mapMat_.map_id K.X)

/-- Identity of the full bigraded Hom complex. -/
def homId (K : Cx (FoamCat P k C)) : (homComplex K K).V := homIncl K K 0 (homIdQ K)

/-- The full identity has bidegree (0,0). -/
theorem homId_deg (K : Cx (FoamCat P k C)) : homId K ∈ (homComplex K K).deg 0 0 :=
  homIncl_homog K K 0 0 _ ((matrixForget_homog K K 0 0 _).1
    ((matrixForget_id K).symm ▸ IsHomog.id))

/-- The quantum-zero identity is closed for the actual commutator. -/
theorem homIdQ_closed (K : Cx (FoamCat P k C)) : (homComplexQ K K 0).d (homIdQ K) = 0 :=
  matrixForget_injective K K 0
    (((matrixForget_d K K 0 _).trans
      ((congrArg (Cx.homDifferential (k := k) (forgetCx K) (forgetCx K)) (matrixForget_id K)).trans
        (Cx.Hom.closed (𝟙 (forgetCx K))))).trans (map_zero (matrixForget K K 0)).symm)

/-- The full identity is closed. -/
theorem homId_closed (K : Cx (FoamCat P k C)) : (homComplex K K).d (homId K) = 0 :=
  (hom_d_incl K K 0 _).trans ((congrArg (homIncl K K 0) (homIdQ_closed K)).trans (map_zero _))

/-- Composition with the identity on the target, on any quantum summand. -/
theorem homId_comp_incl (K L : Cx (FoamCat P k C)) (q : ℤ) (f : (homComplexQ K L q).V) :
    homCompL K L L (homId L) (homIncl K L q f) = homIncl K L q f :=
  (homCompL_incl K L L q 0 f (homIdQ L)).trans
    (homIncl_congr K L (add_zero q) _ f (by
      simp only [matrixForget_compQ, matrixForget_id, Category.comp_id]))

/-- Composition with the identity on the source, on any quantum summand. -/
theorem homComp_id_incl (K L : Cx (FoamCat P k C)) (q : ℤ) (f : (homComplexQ K L q).V) :
    homCompL K K L (homIncl K L q f) (homId K) = homIncl K L q f :=
  (homCompL_incl K K L 0 q (homIdQ K) f).trans
    (homIncl_congr K L (zero_add q) _ f (by
      simp only [matrixForget_compQ, matrixForget_id, Category.id_comp]))

/-- The target identity acts on every finitely supported quantum sum. -/
theorem homId_comp (K L : Cx (FoamCat P k C)) (f : (homComplex K L).V) :
    homCompL K L L (homId L) f = f :=
  LinearMap.congr_fun (GComplex.sum_ext (f := homCompL K L L (homId L)) (g := LinearMap.id)
    fun q f => homId_comp_incl K L q f) f

/-- The source identity acts on every finitely supported quantum sum. -/
theorem homComp_id (K L : Cx (FoamCat P k C)) (f : (homComplex K L).V) :
    homCompL K K L f (homId K) = f :=
  LinearMap.congr_fun (GComplex.sum_ext (f := (homCompL K K L).flip (homId K)) (g := LinearMap.id)
    fun q f => homComp_id_incl K L q f) f

/-- Associativity on three homogeneous quantum summands. -/
theorem homCompL_assoc_incl (K L N O : Cx (FoamCat P k C)) (q r s : ℤ)
    (f : (homComplexQ K L q).V) (g : (homComplexQ L N r).V) (h : (homComplexQ N O s).V) :
    homCompL K L O (homCompL L N O (homIncl N O s h) (homIncl L N r g)) (homIncl K L q f) =
      homCompL K N O (homIncl N O s h) (homCompL K L N (homIncl L N r g) (homIncl K L q f)) := by
  simp only [homCompL_incl]
  apply homIncl_congr K O (add_assoc q r s).symm
  simp only [matrixForget_compQ, Category.assoc]

/-- Associativity for arbitrary finitely supported quantum sums. -/
theorem homCompL_assoc (K L N O : Cx (FoamCat P k C))
    (f : (homComplex K L).V) (g : (homComplex L N).V) (h : (homComplex N O).V) :
    homCompL K L O (homCompL L N O h g) f = homCompL K N O h (homCompL K L N g f) :=
  LinearMap.congr_fun
    (GComplex.sum_ext
      (f := homCompL K L O (homCompL L N O h g))
      (g := (homCompL K N O h).comp (homCompL K L N g)) fun q f =>
      LinearMap.congr_fun
        (GComplex.sum_ext
          (f := ((homCompL K L O).flip (homIncl K L q f)).comp (homCompL L N O h))
          (g := (homCompL K N O h).comp ((homCompL K L N).flip (homIncl K L q f))) fun r g =>
          LinearMap.congr_fun
            (GComplex.sum_ext
              (f := ((homCompL K L O).flip (homIncl K L q f)).comp
                ((homCompL L N O).flip (homIncl L N r g)))
              (g := (homCompL K N O).flip
                (homCompL K L N (homIncl L N r g) (homIncl K L q f)))
              fun s h => homCompL_assoc_incl K L N O q r s f g h) h) g) f

/-- The full bigraded dg category on any small family of actual finite foam complexes
(F l.1191-1200, 1283). All homological and quantum degrees are present. -/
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

/-- Small finite web representatives with their actual generic foam arrows. -/
abbrev finCategory (P : Pigments R) (k : Type) (C : Type) :=
  InducedCategory (FoamCat P k C) fun W : FinWeb C => W.toFoam P k

/-- A canonical small dg category of finite foam complexes, with all quantum degrees. -/
def finDGCat (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] (C : Type) : DGCat k :=
  dgCatOn fun K : Cx.FinModel (finCategory P k C) =>
    (Cx.map (inducedFunctor _)).obj K.toCx

/-- Include a quantum-degree-zero foam matrix in the full Hom complex (F l.1272–1283). -/
def matrixIncl (K L : Cx (FoamCat P k B)) :
    (K.X ⟶ L.X) →ₗ[k] (homComplex K L).V :=
  homIncl K L 0 ∘ₗ
    { toFun := matrixAtZero K L
      map_add' := fun _ _ => funext fun _ => funext fun _ => Subtype.ext rfl
      map_smul' := fun _ _ => funext fun _ => funext fun _ => Subtype.ext rfl }

/-- A homogeneous matrix has the same homological degree in the full Hom. -/
theorem matrixIncl_homog (K L : Cx (FoamCat P k B))
    (h : ℤ) (f : K.X ⟶ L.X) (hf : IsHomog K.deg L.deg h f) :
    matrixIncl K L f ∈ (homComplex K L).deg h 0 := by
  apply homIncl_homog
  intro i j hz
  exact hf i j (fun he => hz (by
    apply Subtype.ext
    exact congrArg (fun m : K.X.X i ⟶ L.X.X j => m.val) he))

/-- The matrix differential agrees with the full Hom differential. -/
theorem matrixIncl_d (K L : Cx (FoamCat P k B)) (f : K.X ⟶ L.X) :
    (homComplex K L).d (matrixIncl K L f) =
      matrixIncl K L (Cx.homDifferential (k := k) K L f) := by
  change (homComplex K L).d (homIncl K L 0 (matrixAtZero K L f)) =
    homIncl K L 0 (matrixAtZero K L (Cx.homDifferential (k := k) K L f))
  rw [hom_d_incl]
  apply congrArg (homIncl K L 0)
  apply matrixForget_injective K L 0
  rw [matrixForget_d, matrixForget_atZero, matrixForget_atZero, Cx.matrixMap_differential]
  rfl

/-- Composition agrees with the full Hom composition in quantum degree zero. -/
theorem matrixIncl_comp (K L M : Cx (FoamCat P k B)) (f : K.X ⟶ L.X) (g : L.X ⟶ M.X) :
    homCompL K L M (matrixIncl L M g) (matrixIncl K L f) = matrixIncl K M (f ≫ g) := by
  change homCompL K L M (homIncl L M 0 (matrixAtZero L M g))
    (homIncl K L 0 (matrixAtZero K L f)) = homIncl K M 0 (matrixAtZero K M (f ≫ g))
  rw [homCompL_incl]
  apply homIncl_congr K M (zero_add 0)
  rw [matrixForget_compQ, matrixForget_atZero, matrixForget_atZero, matrixForget_atZero]
  exact (forgetDegree.mapMat_.map_comp f g).symm

end FoamCat

end ExoticS4.Gl2.Tangle
