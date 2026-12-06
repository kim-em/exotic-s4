module

public import ExoticS4.Paper.PageVerdierCone

/-! # All rational one-color test arrows on the geometric tuples

X 1998–2024 and F 3124–3153. A neutral polynomial can contain factors
of nonzero and opposite Laurent orders. Its action on the identity of a
tuple has bidegree zero, so it has an ordinary homogeneous cycle lift.
-/

@[expose] public noncomputable section

namespace ExoticS4.DetectionPageSewing

open CategoryTheory TauCeti MvPolynomial

variable {k : Type} [Field k] [CharZero k] {σ V : Type}
  [AddCommGroup V] [Module k V]

private def ActsInDegree (G : ℤ → Submodule k V) (f : Module.End k V) (m : ℤ) :=
  ∀ (j : ℤ) (x : V), x ∈ G j → f x ∈ G (m + j)

omit [CharZero k] in
private theorem acts_mul {G : ℤ → Submodule k V} {f g : Module.End k V} {a b : ℤ}
    (hf : ActsInDegree G f a) (hg : ActsInDegree G g b) : ActsInDegree G (f * g) (a + b) :=
  fun j x hx => by simpa only [add_assoc, mul_apply_eq_comp] using hf (b + j) _ (hg j x hx)

private theorem homogeneous_action (G : ℤ → Submodule k V)
    (F : MvPolynomial σ ℚ →+* Module.End k V) (weight : σ → ℤ)
    (hX : ∀ i, ActsInDegree G (F (X i)) (weight i))
    {p : MvPolynomial σ ℚ} {n : ℤ} (hp : p.IsWeightedHomogeneous weight n) :
    ActsInDegree G (F p) n :=
  let Good (d : σ →₀ ℕ) := ActsInDegree G (F (monomial d 1)) (Finsupp.weight weight d)
  have hzero : Good 0 := fun j x hx => by simpa [Good] using hx
  have hadd (d e : σ →₀ ℕ) (hd : Good d) (he : Good e) : Good (d + e) := by
    simpa only [Good, ← map_mul, monomial_mul_monomial, one_mul, map_add] using acts_mul hd he
  have hsingle (i : σ) : Good (Finsupp.single i 1) := by
    simpa only [Good, Finsupp.weight_single, one_smul, X] using hX i
  have hall (d : σ →₀ ℕ) : Good d := Finsupp.induction_linear d hzero hadd fun i m =>
    Nat.recOn m (by simpa using hzero) fun n hn => by
      simpa only [Nat.succ_eq_add_one, Finsupp.single_add] using hadd _ _ hn (hsingle i)
  have hconst (r : ℚ) : F (C r) = algebraMap k _ (algebraMap ℚ k r) :=
    DFunLike.congr_fun (RingHom.ext_rat (F.comp C)
      ((algebraMap k (Module.End k V)).comp (algebraMap ℚ k))) r
  hp.induction_on (motive := fun f _ => ActsInDegree G (F f) n)
    (fun j _ _ => by simp)
    (fun _ _ _ _ h g j x hx => by simpa using (G _).add_mem (h j x hx) (g j x hx))
    (fun d r hd j x hx => by
      simpa only [C_mul_monomial, mul_one] using
        (show (F (C r * monomial d 1)) x ∈ G (n + j) from by
          simpa only [map_mul, mul_apply_eq_comp, hconst, Module.algebraMap_end_apply, ← hd]
            using (G _).smul_mem (algebraMap ℚ k r) (hall d j x hx)))

variable {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {loops : BasedPageLoops pin}
  {lifts : ∀ j, CapLift S.eval j} (C : DetectionPageSewing S loops lifts)

omit [CharZero k] in
private theorem transfer_degree {A B : GComplex k} (e : A = B) {x : A.H} {y : B.H}
    (h : HEq x y) {m n : ℤ} (hx : x ∈ A.Hdeg m n) : y ∈ B.Hdeg m n :=
  match e, h with | rfl, .rfl => hx

private theorem ordinaryCoeff_degree (a : S.Tuple) (w : loops.Words × ℤ) :
    C.ordinaryCoeff a w ∈ (C.ordinary.Hom _ _).Hdeg (-2 * w.2) (2 * w.2) :=
  transfer_degree (congrArg (fun b => C.ordinary.Hom b b) (C.placedObject a w.1.1))
    (C.ordinaryCoeff_eq a w.1 w.2).symm
    (((C.place a w.1.1).map _ _).mapH_mem_Hdeg ((C.reading a w.1).coeff_deg w.2))

/-- Acting on the ordinary identity with any rational test permitted by
the pin gives a neutral cohomology class, including mixed Laurent orders
(F 3124–3153). Only the ordinary polynomial action is used. -/
theorem denominatorClass_degree (a : S.Tuple) (d : SweepAlgebra.oneColorDenominators loops.atPin) :
    let b := C.tuple a
    let E := C.ordinary.Hom b b
    (C.targetFractions a a).ordinaryAction d.val (E.cls (C.ordinary.id b) (C.ordinary.id_closed b))
      ∈ E.Hdeg 0 0 :=
  let b := C.tuple a
  let E := C.ordinary.Hom b b
  let grading (m : ℤ) := E.Hdeg (-2 * m) (2 * m)
  have hX (w : loops.Words × ℤ) : ActsInDegree grading
      ((C.targetFractions a a).ordinaryAction (X w)) w.2 := fun j x hx => by
    simpa only [C.target_X, grading, mul_add] using
      (C.ordinary.comp b b b).mapH₂_mem_Hdeg (C.ordinaryCoeff_degree a w) hx
  have hid := E.cls_mem_Hdeg (C.ordinary.id_closed b) (C.ordinary.id_deg b)
  by simpa only [grading, mul_zero, add_zero] using
    homogeneous_action grading _ Prod.snd hX d.property.1 0 _ (by simpa [grading] using hid)

/-- A neutral cycle in the ordinary tuple Hom representing the joint
polynomial acting on its identity (F 3151–3153). -/
def denominatorCycle (a : S.Tuple) (d : SweepAlgebra.oneColorDenominators loops.atPin) :
    (C.ordinary.Hom (C.tuple a) (C.tuple a)).ZeroCycle :=
  let h := (C.ordinary.Hom _ _).exists_cls_of_mem_Hdeg (C.denominatorClass_degree a d)
  ⟨⟨h.choose, h.choose_spec.choose⟩, h.choose_spec.choose_spec.1⟩

/-- The cycle represents the specified joint polynomial on the tuple,
independently of the choice of homogeneous representative (F 3151–3153). -/
theorem denominatorCycle_class (a : S.Tuple) (d : SweepAlgebra.oneColorDenominators loops.atPin) :
    let b := C.tuple a
    let E := C.ordinary.Hom b b
    let z := C.denominatorCycle a d
    E.cls z.val.val z.val.property = (C.targetFractions a a).ordinaryAction d.val
      (E.cls (C.ordinary.id b) (C.ordinary.id_closed b)) :=
  ((C.ordinary.Hom _ _).exists_cls_of_mem_Hdeg (C.denominatorClass_degree a d)).choose_spec.choose_spec.2

/-- The marked ordinary arrow at each internal translate of the tuple
for every admitted rational polynomial (F 302–310, 3124–3153). -/
def denominatorArrow (a : S.Tuple) (q : ℤ) (d : SweepAlgebra.oneColorDenominators loops.atPin) :
    End (C.hullTuple a q) := End.of (C.hullOfCycle a q (C.denominatorCycle a d))

end ExoticS4.DetectionPageSewing
