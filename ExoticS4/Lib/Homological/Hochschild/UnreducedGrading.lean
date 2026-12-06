module

public import ExoticS4.Lib.Homological.Hochschild.UnreducedInclusion
public import ExoticS4.Lib.Homological.Hochschild.Complex

/-!
# The internal bigrading and `GComplex` of unreduced cyclic tensors

Unreduced cyclic Hochschild tensors carry an internal `(h, q)` bigrading with `h = -length`
and `q = coeff.weight + path.weight`, and their square-zero cyclic boundary `Unreduced.boundary`
has bidegree `(1, 0)` (paper X, lines 3980–3984). The inclusion `Unreduced.insert` from
positive cyclic tensors is a degree-preserving chain map `insertHom` for every `DGCat`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Hochschild.Unreduced

open DirectSum

variable {k : Type} [CommRing k] {C : DGCat k}

namespace Path

/-- Number of bar slots, including weight-zero slots. -/
def length {a b : C.Obj} : Path C a b → ℕ
  | .nil _ => 0
  | .cons _ p => p.length + 1

/-- Total quantum weight of the bar path. -/
def weight {a b : C.Obj} : Path C a b → ℕ
  | .nil _ => 0
  | .cons f p => f.weight + p.weight

@[simp] theorem append_nil {a b : C.Obj} (p : Path C a b) : p.append (.nil b) = p := by
  induction p <;> simp_all [append]

@[simp] theorem length_append {a b c : C.Obj} (p : Path C a b) (s : Path C b c) :
    (p.append s).length = p.length + s.length := by
  induction p <;> simp_all [append, length, add_right_comm, add_assoc]

@[simp] theorem weight_append {a b c : C.Obj} (p : Path C a b) (s : Path C b c) :
    (p.append s).weight = p.weight + s.weight := by
  induction p <;> simp_all [append, weight, add_assoc]

@[simp] theorem length_forget {a b : C.Obj} (p : Hochschild.Path C a b) :
    (forget p).length = p.length := by
  induction p <;> simp_all [forget, length, Hochschild.Path.length]

@[simp] theorem weight_forget {a b : C.Obj} (p : Hochschild.Path C a b) :
    (forget p).weight = p.weight := by
  induction p <;> simp_all [forget, weight, Hochschild.Path.weight]

@[simp] theorem length_reduce {a b : C.Obj} (p : Path C a b) (hp : p.Positive) :
    (p.reduce hp).length = p.length := by
  induction p <;> simp_all [reduce, length, Hochschild.Path.length]

@[simp] theorem weight_reduce {a b : C.Obj} (p : Path C a b) (hp : p.Positive) :
    (p.reduce hp).weight = p.weight := by
  induction p <;> simp_all [reduce, weight, Hochschild.Path.weight]

end Path

/-- The `(h, q)` bidegree of an unreduced cyclic word. -/
def Word.degree (w : Word C) : ℤ × ℤ :=
  (-(w.path.length : ℤ), ((w.coeff.weight + w.path.weight : ℕ) : ℤ))

@[simp] theorem degree_forget (w : Hochschild.Word C) :
    (forget w).degree = w.degree := by
  rcases w with ⟨a, e, g, p⟩
  simp [forget, Word.degree, Hochschild.Word.degree,
    Hochschild.OpenWord.hdeg, Hochschild.OpenWord.weight]

/-- Projection of formal unreduced words onto one bidegree. -/
def rawBidegProject (d : ℤ × ℤ) : Raw C →ₗ[k] Raw C :=
  Finsupp.lsum k fun w => LinearMap.toSpanSingleton k (Raw C)
    (if w.degree = d then Finsupp.single w 1 else 0)

@[simp] theorem rawBidegProject_single (d : ℤ × ℤ) (w : Word C) (r : k) :
    rawBidegProject d (Finsupp.single w r) = if w.degree = d then Finsupp.single w r else 0 := by
  simp [rawBidegProject, smul_ite]

private theorem rawBidegProject_addRel (d : ℤ × ℤ) (u v w : Word C)
    (huv : u.degree = v.degree) (huw : u.degree = w.degree) :
    rawBidegProject d (Finsupp.single u 1 - (Finsupp.single v 1 + Finsupp.single w 1)) =
      if u.degree = d then
        Finsupp.single u 1 - (Finsupp.single v 1 + Finsupp.single w 1) else 0 := by
  split_ifs <;> simp_all

private theorem rawBidegProject_smulRel (d : ℤ × ℤ) (r : k) (u v : Word C)
    (huv : u.degree = v.degree) :
    rawBidegProject d (Finsupp.single u 1 - r • Finsupp.single v 1) =
      if u.degree = d then Finsupp.single u 1 - r • Finsupp.single v 1 else 0 := by
  split_ifs <;> simp_all

/-- Unreduced tensor relations are homogeneous in both gradings. -/
theorem relation_homogeneous {x : Raw C} (hx : Relation C x) :
    ∃ e : ℤ × ℤ, ∀ d, rawBidegProject d x = if e = d then x else 0 := by
  cases hx with
  | coeff_add f g hq p =>
    exact ⟨(cyclic C (f.add g hq) p).degree, fun d =>
      rawBidegProject_addRel d _ _ _ rfl (by
        simp [cyclic, Word.degree, Arrow.add, hq])⟩
  | coeff_smul r f p =>
    exact ⟨(cyclic C (f.smul r) p).degree, fun d =>
      rawBidegProject_smulRel d r _ _ rfl⟩
  | bar_add g p f f' hq s =>
    exact ⟨(barSlot C g p (f.add f' hq) s).degree, fun d =>
      rawBidegProject_addRel d _ _ _
        (by simp [barSlot, cyclic, Word.degree, Path.length, Path.weight, Arrow.add])
        (by simp [barSlot, cyclic, Word.degree, Path.length, Path.weight, Arrow.add, hq])⟩
  | bar_smul r g p f s =>
    exact ⟨(barSlot C g p (f.smul r) s).degree, fun d =>
      rawBidegProject_smulRel d r _ _
        (by simp [barSlot, cyclic, Word.degree, Path.length, Path.weight, Arrow.smul])⟩

theorem bidegProject_relation_zero (d : ℤ × ℤ) {x : Raw C} (hx : Relation C x) :
    (relations C).mkQ (rawBidegProject d x) = 0 :=
  (relation_homogeneous hx).elim fun _ he => by
    simp only [he d, apply_ite, relation_zero C hx, map_zero, ite_self]

/-- Projection onto one homogeneous component of unreduced cyclic tensors. -/
def bidegProject (d : ℤ × ℤ) : Chains C →ₗ[k] Chains C :=
  lift C ((relations C).mkQ ∘ₗ rawBidegProject d) (fun _ hx => bidegProject_relation_zero d hx)

@[simp] theorem bidegProject_mkQ (d : ℤ × ℤ) (x : Raw C) :
    bidegProject d ((relations C).mkQ x) = (relations C).mkQ (rawBidegProject d x) := rfl

@[simp] theorem bidegProject_tensor (d : ℤ × ℤ) (w : Word C) :
    bidegProject d (tensor C w) = if w.degree = d then tensor C w else 0 := by
  simpa only [tensor, rawBidegProject_single, apply_ite, map_zero] using
    bidegProject_mkQ d (Finsupp.single w 1)

variable (C) in
/-- Formal degree `(h, q)` submodule before multilinearity. -/
def rawDegree (h q : ℤ) : Submodule k (Raw C) :=
  Submodule.span k {x | ∃ w : Word C, w.degree = (h, q) ∧ x = Finsupp.single w 1}

variable (C) in
/-- Homogeneous piece of unreduced cyclic tensors. -/
def degree (h q : ℤ) : Submodule k (Chains C) :=
  (rawDegree C h q).map (relations C).mkQ

theorem degree_le {h q : ℤ} {S : Submodule k (Chains C)}
    (hS : ∀ w : Word C, w.degree = (h, q) → tensor C w ∈ S) : degree C h q ≤ S :=
  Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 fun _ ⟨w, hw, he⟩ => he ▸ hS w hw)

theorem tensor_mem_degree (w : Word C) : tensor C w ∈ degree C w.degree.1 w.degree.2 :=
  Submodule.mem_map_of_mem (Submodule.subset_span ⟨w, rfl, rfl⟩)

theorem degree_h {h q : ℤ} (hh : 0 < h) : degree C h q = ⊥ := by
  refine eq_bot_iff.2 (degree_le fun w hw => ?_)
  have : w.degree.1 ≤ 0 := by simp [Word.degree]
  rw [hw] at this
  omega

theorem degree_q_neg {h q : ℤ} (hq : q < 0) : degree C h q = ⊥ := by
  refine eq_bot_iff.2 (degree_le fun w hw => ?_)
  have hnonneg : (0 : ℤ) ≤ ((w.coeff.weight + w.path.weight : ℕ) : ℤ) := Nat.cast_nonneg _
  have hqw : q = ((w.coeff.weight + w.path.weight : ℕ) : ℤ) := (Prod.mk.inj hw).2.symm
  omega

theorem bidegProject_of_mem (d e : ℤ × ℤ) {x : Chains C} (hx : x ∈ degree C d.1 d.2) :
    bidegProject e x = if d = e then x else 0 := by
  by_cases h : d = e
  · simpa only [LinearMap.mem_eqLocus, LinearMap.id_apply, ite_eq_left h] using
      (degree_le (S := LinearMap.eqLocus (bidegProject e) LinearMap.id) fun w hw => by
        simp only [LinearMap.mem_eqLocus, bidegProject_tensor, hw, Prod.eta, ite_eq_left h,
          LinearMap.id_apply]) hx
  · simpa only [LinearMap.mem_ker, ite_eq_right h] using
      (degree_le (S := LinearMap.ker (bidegProject e)) fun w hw => by
        simp only [LinearMap.mem_ker, bidegProject_tensor, hw, Prod.eta, ite_eq_right h]) hx

theorem mem_of_tensors (S : Submodule k (Chains C)) (hS : ∀ w : Word C, tensor C w ∈ S) :
    ∀ x : Chains C, x ∈ S := by
  refine (relations C).mkQ_surjective.forall.2 ?_
  exact fun x => Finsupp.induction_linear x (by simp)
    (fun x y hx hy => by simpa only [map_add] using S.add_mem hx hy)
    (fun w r => by
      simpa only [tensor, ← map_smul, Finsupp.smul_single_one] using S.smul_mem r (hS w))

theorem iSup_degree : (⨆ d : ℤ × ℤ, degree C d.1 d.2) = ⊤ :=
  eq_top_iff.2 fun x _ => mem_of_tensors _
    (fun w => Submodule.mem_iSup_of_mem w.degree (tensor_mem_degree w)) x

theorem degree_isInternal : DirectSum.IsInternal (fun d : ℤ × ℤ => degree C d.1 d.2) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  exact ⟨fun d => Submodule.disjoint_def.2 fun x hx hy => by
    simpa only [LinearMap.mem_ker, bidegProject_of_mem d d hx, ite_eq_left rfl, ite_true] using
      (show (⨆ e : ℤ × ℤ, ⨆ (_ : e ≠ d), degree C e.1 e.2) ≤
          LinearMap.ker (bidegProject d) from
        iSup₂_le fun e he => degree_le fun w hw => by
          simp only [LinearMap.mem_ker, bidegProject_tensor, hw, Prod.eta,
            ite_eq_right he]) hy,
    iSup_degree⟩

/-- Internal bidegree decomposition of unreduced cyclic tensors. -/
def chainDecomp : (⨁ d : ℤ × ℤ, degree C d.1 d.2) ≃ₗ[k] Chains C :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap _) degree_isInternal

theorem chainDecomp_symm_of_mem (d : ℤ × ℤ) {x : Chains C} (hx : x ∈ degree C d.1 d.2) :
    chainDecomp.symm x = DirectSum.lof k (ℤ × ℤ) (fun d => degree C d.1 d.2) d ⟨x, hx⟩ :=
  (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_of _ d ⟨x, hx⟩).symm

/-- Homological parity operator on unreduced cyclic tensors. -/
def parity : Chains C →ₗ[k] Chains C :=
  DirectSum.toModule k (ℤ × ℤ) (Chains C)
      (fun d => (((Int.negOnePow d.1 : ℤ) : k) • (degree C d.1 d.2).subtype)) ∘ₗ
    chainDecomp.symm.toLinearMap

theorem parity_of_mem {h q : ℤ} {x : Chains C} (hx : x ∈ degree C h q) :
    parity x = (Int.negOnePow h : ℤ) • x := by
  simp only [parity, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    chainDecomp_symm_of_mem (h, q) hx, DirectSum.toModule_lof, LinearMap.smul_apply,
    Submodule.subtype_apply, Int.cast_smul_eq_zsmul]

theorem headTensor_mem {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (f : Arrow C b c) (s : Path C c e) :
    headTensor g p f s ∈
      degree C (-((p.length + s.length + 1 : ℕ) : ℤ) + 1)
        ((g.weight + p.weight + f.weight + s.weight : ℕ) : ℤ) := by
  cases s with
  | nil =>
    simpa [headTensor, OpenWord.contract, cyclic, Word.degree,
      Path.length, Path.weight, neg_add_rev, add_comm, add_left_comm, add_assoc] using
      tensor_mem_degree (cyclic C (f.comp g) p)
  | cons y s =>
    simpa [headTensor, OpenWord.contract, cyclic, Word.degree,
      Path.length, Path.weight, neg_add_rev, add_comm, add_left_comm, add_assoc] using
      tensor_mem_degree (cyclic C g (p.append (.cons (f.comp y) s)))

theorem tailEval_mem {a b e : C.Obj} (g : Arrow C e a) (p : Path C a b) (s : Path C b e) :
    tailEval g p s ∈ degree C (-((p.length + s.length : ℕ) : ℤ) + 1)
      ((g.weight + p.weight + s.weight : ℕ) : ℤ) := by
  induction s generalizing a with
  | nil => simp
  | cons f s ih =>
    exact (tailEval_cons g p f s).symm ▸ sub_mem
      (by simpa [Path.length, Path.weight, add_comm, add_left_comm, add_assoc] using
        headTensor_mem g p f s)
      (by simpa [Path.length, Path.weight, add_comm, add_left_comm, add_assoc] using
        ih g (p.append (.cons f (.nil _))))

theorem firstEval_mem {a b : C.Obj} (g : Arrow C b a) (p : Path C a b) :
    firstEval (cyclic C g p) ∈ degree C (-(p.length : ℤ) + 1)
      ((g.weight + p.weight : ℕ) : ℤ) := by
  cases p with
  | nil => simp [firstEval, firstFace, cyclic]
  | cons f p =>
    simpa [firstEval, firstFace, tensor, cyclic, Word.degree,
      Path.length, Path.weight, neg_add_rev, add_assoc] using
      tensor_mem_degree (cyclic C (g.comp f) p)

theorem boundaryEval_mem {a b : C.Obj} (g : Arrow C b a) (p : Path C a b) :
    boundaryEval (cyclic C g p) ∈ degree C (-(p.length : ℤ) + 1)
      ((g.weight + p.weight : ℕ) : ℤ) :=
  (boundaryEval_eq g p).symm ▸ sub_mem (firstEval_mem g p)
    (by simpa [Path.length, Path.weight] using tailEval_mem g (.nil a) p)

theorem boundary_mem {h q : ℤ} {x : Chains C} (hx : x ∈ degree C h q) :
    boundary C x ∈ degree C (h + 1) q := by
  refine (degree_le (S := (degree C (h + 1) q).comap (boundary C)) ?_) hx
  rintro ⟨a, b, g, p⟩ hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
  simpa only [Submodule.mem_comap, boundary_tensor, cyclic, Word.degree] using
    boundaryEval_mem g p

variable (C) in
/-- The full unreduced cyclic Hochschild `GComplex` of the degree-zero arrows of `C`. -/
def complex : GComplex k where
  V := Chains C
  deg := degree C
  d := boundary C
  sgn := parity
  isInternal := degree_isInternal
  d_sq := boundary_sq C
  d_deg := fun _ _ _ hx => boundary_mem hx
  sgn_deg := fun _ _ _ hx => parity_of_mem hx

theorem insert_mem_degree {h q : ℤ} {x : Hochschild.Chains C}
    (hx : x ∈ Hochschild.degree C h q) : insert C x ∈ degree C h q := by
  refine (Hochschild.degree_le (S := (degree C h q).comap (insert C)) ?_) hx
  intro w hw
  have hdeg : (forget w).degree = (h, q) := (degree_forget w).trans hw
  obtain ⟨hh, hq⟩ := Prod.mk.inj hdeg
  rw [Submodule.mem_comap, insert_tensor, ← hh, ← hq]
  exact tensor_mem_degree (forget w)

theorem project_mem_degree {h q : ℤ} {x : Chains C} (hx : x ∈ degree C h q) :
    project C x ∈ Hochschild.degree C h q := by
  refine (degree_le (S := (Hochschild.degree C h q).comap (project C)) ?_) hx
  rintro ⟨a, b, g, p⟩ hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
  simp only [Submodule.mem_comap, project_tensor]
  by_cases hp : p.Positive
  · simpa [evaluate_positive g p hp, Hochschild.cyclic, Hochschild.Word.degree,
      Hochschild.OpenWord.hdeg, Hochschild.OpenWord.weight, Word.degree] using
      Hochschild.tensor_mem_degree (Hochschild.cyclic C g (p.reduce hp))
  · simp [evaluate_degenerate g p hp]

variable (C) in
/-- The inclusion of positive cyclic tensors as a degree-preserving chain map. -/
def insertHom : GComplex.Hom (Hochschild.complex C) (complex C) where
  f := insert C
  comm := (boundary_insert (C := C)).symm
  deg_le _ _ _ hx := insert_mem_degree hx

end ExoticS4.Hochschild.Unreduced
