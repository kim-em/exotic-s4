/-
Chain-level lifting through the quantum-graded end (F l.1334–1354).
-/
module

public import ExoticS4.Lib.Strict.QGraded
public import ExoticS4.Lib.Homological.DeformationRetract

/-! # Transfer in the quantum-graded transformation tower

A coefficientwise contraction gives a linear primitive on each negative column.
Consequently the end can be lifted starting with any compatible finite prefix,
including prescribed first and second homotopies.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict

open DGCat

variable {k : Type} [CommRing k] {C D : DGCat k}
variable {U V : DGFunctor C D} (hC : C.IsLinear)

namespace Fam

private theorem iterMap_eq_on {F F' : Fam C.grLin} (f g : Hom F F')
    {S : ∀ a, Submodule k (F.X a)}
    (hfg : ∀ a x, x ∈ S a → f a x = g a x) :
    ∀ n a x, x ∈ iterSub S n a → iterMap f n a x = iterMap g n a x
  | 0, a, x, hx => hfg a x hx
  | n + 1, a, x, hx => by
    funext b
    exact LinearMap.ext fun y => iterMap_eq_on f g hfg n b (x b y) (hx b y)

private theorem iterMap_id_apply {F : Fam C.grLin} :
    ∀ n a (x : (F.iter n).X a), iterMap (fun _ => LinearMap.id) n a x = x
  | 0, _, _ => rfl
  | n + 1, a, x => by
    funext b
    exact LinearMap.ext fun y => iterMap_id_apply n b (x b y)

end Fam

/-- A degree-zero model for every coefficient Hom in the restricted end
(F l.1334–1350). The models need no action of the input arrows. -/
structure QTransferData (U V : DGFunctor C D) where
  /-- A model for each Hom between the two functors. -/
  model : C.Obj → C.Obj → GComplex k
  /-- The chosen bigraded chain retraction onto the model. -/
  retract : ∀ a b, GComplex.DeformationRetract (D.Hom (U.obj a) (V.obj b)) (model a b)
  /-- The model has chains only in homological degree zero. -/
  concentrated : ∀ a b h q, h ≠ 0 → (model a b).deg h q = ⊥

namespace QTransferData

variable (R : QTransferData U V)

/-- Coefficient homotopies viewed as a map of families with the initial endpoint fixed
(F l.1334–1337). -/
def familyHomotopy (a : C.grLin.Obj) :
    Fam.Hom ((qCoeff hC U V).B a) ((qCoeff hC U V).B a) :=
  fun b => (R.retract a.1 b.1).homotopy

/-- Apply the same coefficient homotopy at the end of each composable string
(F l.1334–1340). -/
def columnHomotopy (n : ℕ) : (qCoeff hC U V).Col n →ₗ[k] (qCoeff hC U V).Col n :=
  LinearMap.pi fun a => (Fam.iterMap (familyHomotopy hC R a) n a).comp (LinearMap.proj a)

theorem columnHomotopy_deg (n : ℕ) {t : ℤ} {φ : (qCoeff hC U V).Col n}
    (hφ : φ ∈ (qCoeff hC U V).colDeg n t) :
    R.columnHomotopy hC n φ ∈ (qCoeff hC U V).colDeg n (t - 1) :=
  fun a => Fam.iterMap_mem (familyHomotopy hC R a)
    (fun b _ hx => (R.retract a.1 b.1).homotopy_deg hx) n a _ (hφ a)

/-- In nonzero internal homological degree the column contraction is a primitive of
each cocycle. The linear splitting makes projectivity of the strings unnecessary
(F l.1334–1340). -/
theorem column_primitive (n : ℕ) {t : ℤ} (ht : t ≠ 0)
    {φ : (qCoeff hC U V).Col n} (hφ : φ ∈ (qCoeff hC U V).colDeg n t)
    (hd : (qCoeff hC U V).dv n φ = 0) :
    (qCoeff hC U V).dv n (R.columnHomotopy hC n φ) = φ := by
  let M := qCoeff hC U V
  have hsum : ∀ a : C.grLin.Obj, M.dv n (R.columnHomotopy hC n φ) a +
      R.columnHomotopy hC n (M.dv n φ) a = φ a := by
    intro a
    let H := familyHomotopy hC R a
    let d := M.d a
    change Fam.iterMap d n a (Fam.iterMap H n a (φ a)) +
      Fam.iterMap H n a (Fam.iterMap d n a (φ a)) = φ a
    rw [Fam.iterMap_comp_apply, Fam.iterMap_comp_apply, ← LinearMap.add_apply, ← Pi.add_apply,
      ← Fam.iterMap_add]
    have h := Fam.iterMap_eq_on (fun b => d b ∘ₗ H b + H b ∘ₗ d b)
      (fun _ => LinearMap.id) (S := fun b => M.deg a b t) (fun b x hx => by
        let r := R.retract a.1 b.1
        have hp := r.project.deg_le t (b.2 - a.2) hx
        change r.project.f x ∈ (R.model a.1 b.1).deg t (b.2 - a.2) at hp
        rw [R.concentrated a.1 b.1 _ _ ht, Submodule.mem_bot] at hp
        change (D.Hom (U.obj a.1) (V.obj b.1)).d (r.homotopy x) +
          r.homotopy ((D.Hom (U.obj a.1) (V.obj b.1)).d x) = x
        simpa only [map_zero, hp, sub_zero] using r.contract x) n a (φ a) (hφ a)
    change Fam.iterMap (fun b => d b ∘ₗ H b + H b ∘ₗ d b) n a (φ a) = φ a
    rw [h, Fam.iterMap_id_apply]
  funext a
  have hdz : M.dv n φ = 0 := hd
  simpa only [hdz, map_zero, Pi.zero_apply, add_zero] using hsum a

include R in
/-- The retract supplies precisely the negative exactness used by quantum rigidity
(F l.1334–1340). -/
theorem noNegHom : NoNegHomQ U V :=
  fun a b _ _ ht x hx hd =>
    ⟨(R.retract a b).homotopy x, (R.retract a b).homotopy_deg hx,
      (R.retract a b).primitive_of_ne_zero (R.concentrated a b) (ne_of_lt ht) hx hd⟩

include R in
/-- The cochain model of the derived end has no negative cohomology
(F l.1334–1340). -/
theorem exists_primitive_of_neg {n : ℤ} (hn : n < 0)
    {φ : (qCoeff hC U V).tower.Tot}
    (hφ : φ ∈ (qCoeff hC U V).tower.totDeg n) (hD : (qCoeff hC U V).tower.D φ = 0) :
    ∃ ψ ∈ (qCoeff hC U V).tower.totDeg (n - 1), (qCoeff hC U V).tower.D ψ = φ :=
  (qCoeff hC U V).tower.exists_primitive_of_neg
    (fun s _ ht y hy hd => ⟨R.columnHomotopy hC s y, R.columnHomotopy_deg hC s hy,
      R.column_primitive hC s (ne_of_lt ht) hy hd⟩) hn hφ hD

/-- The projected objectwise components detect the zero class of a transformation
(F l.1334–1340). -/
theorem exists_primitive_of_project_zero {φ : (qCoeff hC U V).tower.Tot}
    (hφ : φ ∈ (qCoeff hC U V).tower.totDeg 0) (hD : (qCoeff hC U V).tower.D φ = 0)
    (hp : ∀ a : C.grLin.Obj, (R.retract a.1 a.1).project.f (φ 0 a) = 0) :
    ∃ ψ ∈ (qCoeff hC U V).tower.totDeg (-1), (qCoeff hC U V).tower.D ψ = φ := by
  let T := (qCoeff hC U V).tower
  let y := R.columnHomotopy hC 0 (φ 0)
  have hy : y ∈ T.deg 0 (-1) := R.columnHomotopy_deg hC 0 (t := 0) (hφ 0)
  have hd : T.d 0 (φ 0) = 0 := (T.D_zero φ).symm.trans (congrFun hD 0)
  have hdy : T.d 0 y = φ 0 := funext fun a =>
    (R.retract a.1 a.1).primitive (congrFun hd a) (hp a)
  obtain ⟨ψ, hψ, h, _⟩ := T.exists_primitive_of_zeroth hφ hD
    (fun s hs z hz hdz => ⟨R.columnHomotopy hC s z, R.columnHomotopy_deg hC s hz,
      R.column_primitive hC s (by omega) hz hdz⟩) hy hdy
  exact ⟨ψ, hψ, h⟩

/-- Apply the linear contraction to each successive naturality residual. The supplied
prefix is copied verbatim (F l.1334–1354). -/
def extend (m : ℕ) (φ₀ : (qCoeff hC U V).tower.Tot) : (qCoeff hC U V).tower.Tot
  | 0 => φ₀ 0
  | s + 1 =>
    if s + 1 < m then φ₀ (s + 1)
    else (Tower.sign s : k) • R.columnHomotopy hC (s + 1)
      ((qCoeff hC U V).δ s (extend m φ₀ s))

private theorem delta_d_eq_zero (T : Tower k) (φ : T.Tot) (s : ℕ) (h : T.D φ s = 0) :
    T.δ s (T.d s (φ s)) = 0 := by
  cases s with
  | zero => rw [T.D_zero] at h; rw [h, map_zero]
  | succ s =>
    have he := congrArg (T.δ (s + 1)) h
    simp only [Tower.D_succ, map_add, map_smul, T.δ_sq, add_zero, map_zero] at he
    simpa only [smul_smul, Tower.sign_mul_self, one_smul, smul_zero] using
      congrArg ((Tower.sign (s + 1) : k) • ·) he

/-- The recursive lift preserves the prescribed partial transformation and solves the
total differential equation in every length (F l.1334–1354). -/
theorem extend_spec {m : ℕ} (hm : 2 ≤ m) (φ₀ : (qCoeff hC U V).tower.Tot)
    (hdeg : ∀ s < m, φ₀ s ∈ (qCoeff hC U V).tower.deg s (0 - (s : ℤ)))
    (hclosed : ∀ s < m, (qCoeff hC U V).tower.D φ₀ s = 0) :
    ∀ s, (R.extend hC m φ₀) s ∈ (qCoeff hC U V).tower.deg s (0 - (s : ℤ)) ∧
      (qCoeff hC U V).tower.D (R.extend hC m φ₀) s = 0 ∧
      (s < m → (R.extend hC m φ₀) s = φ₀ s) := by
  let T := (qCoeff hC U V).tower
  let φ := R.extend hC m φ₀
  change ∀ s, φ s ∈ T.deg s (0 - (s : ℤ)) ∧ T.D φ s = 0 ∧ (s < m → φ s = φ₀ s)
  intro s
  induction s with
  | zero =>
    refine ⟨hdeg 0 (by omega), ?_, fun _ => rfl⟩
    rw [Tower.D_zero, show φ 0 = φ₀ 0 from rfl]
    exact (T.D_zero φ₀).symm.trans (hclosed 0 (by omega))
  | succ s ih =>
    by_cases hs : s + 1 < m
    · have he : φ (s + 1) = φ₀ (s + 1) := ite_eq_left hs
      refine ⟨he ▸ hdeg (s + 1) hs, ?_, fun _ => he⟩
      rw [T.D_succ, he, ih.2.2 (by omega), ← T.D_succ]
      exact hclosed _ hs
    · have he : φ (s + 1) = (Tower.sign s : k) • R.columnHomotopy hC (s + 1)
          (T.δ s (φ s)) := ite_eq_right hs
      have hz := T.δ_deg s _ _ ih.1
      have hd : T.d (s + 1) (T.δ s (φ s)) = 0 :=
        (T.d_δ s (φ s)).trans (delta_d_eq_zero T φ s ih.2.1)
      have ht : (0 : ℤ) - s ≠ 0 := by omega
      have hfill : T.d (s + 1) (R.columnHomotopy hC (s + 1) (T.δ s (φ s))) =
          T.δ s (φ s) := R.column_primitive hC (s + 1) ht hz hd
      refine ⟨?_, ?_, fun h => (hs h).elim⟩
      · rw [he]
        have hh := R.columnHomotopy_deg hC (s + 1) hz
        rw [show (0 : ℤ) - (s + 1 : ℕ) = 0 - s - 1 by omega]
        exact Submodule.smul_mem _ _ hh
      · rw [T.D_succ, he, map_smul]
        rw [hfill, Tower.sign_succ, neg_smul, smul_smul, Tower.sign_mul_self,
          one_smul, neg_add_cancel]

include R in
/-- Any compatible finite prefix extends, so a chosen geometric length-two primitive
can be retained (F l.1334–1354). -/
theorem exists_extension {m : ℕ} (hm : 2 ≤ m) (φ₀ : (qCoeff hC U V).tower.Tot)
    (hdeg : ∀ s < m, φ₀ s ∈ (qCoeff hC U V).tower.deg s (0 - (s : ℤ)))
    (hclosed : ∀ s < m, (qCoeff hC U V).tower.D φ₀ s = 0) :
    ∃ φ ∈ (qCoeff hC U V).tower.totDeg 0, (qCoeff hC U V).tower.D φ = 0 ∧
      ∀ s < m, φ s = φ₀ s :=
  ⟨R.extend hC m φ₀, fun s => (R.extend_spec hC hm φ₀ hdeg hclosed s).1,
    funext fun s => (R.extend_spec hC hm φ₀ hdeg hclosed s).2.1,
    fun s => (R.extend_spec hC hm φ₀ hdeg hclosed s).2.2⟩

/-- Closed components whose naturality defect has zero projection extend to
all lengths. The first homotopy is obtained by applying the Hom contraction to
that defect (F l.1334–1354). -/
theorem exists_cocycle (x : (qCoeff hC U V).Col 0)
    (hx : x ∈ (qCoeff hC U V).colDeg 0 0) (hdx : (qCoeff hC U V).dv 0 x = 0)
    (hnat : ∀ (a b : C.grLin.Obj) (f : C.grLin.Hom a b),
      (R.retract a.1 b.1).project.f ((qCoeff hC U V).δ 0 x a b f) = 0) :
    ∃ φ ∈ (qCoeff hC U V).tower.totDeg 0, (qCoeff hC U V).tower.D φ = 0 ∧ φ 0 = x := by
  let M := qCoeff hC U V
  let y := R.columnHomotopy hC 1 (M.δ 0 x)
  have hy : y ∈ M.colDeg 1 (-1) :=
    R.columnHomotopy_deg hC 1 (M.tower.δ_deg 0 0 x hx)
  have hclosed : M.dv 1 (M.δ 0 x) = 0 := by rw [M.dv_δ, hdx, map_zero]
  have hdy : M.dv 1 y = M.δ 0 x := by
    funext a b
    apply LinearMap.ext
    intro f
    exact (R.retract a.1 b.1).primitive
      (LinearMap.congr_fun (congrFun (congrFun hclosed a) b) f) (hnat a b f)
  let seed : M.tower.Tot := Function.update (Function.update 0 0 x) 1 y
  have h0 : seed 0 = x := by simp [seed]
  have h1 : seed 1 = y := by simp [seed]
  obtain ⟨φ, hφ, hD, he⟩ := R.exists_extension hC (m := 2) le_rfl seed
    (fun s hs => by
      obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
      · rw [h0]; exact hx
      · rw [h1]; exact hy)
    (fun s hs => by
      obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
      · rw [M.tower.D_zero, h0]; exact hdx
      · have hdy' : M.tower.d 1 y = M.tower.δ 0 x := hdy
        rw [M.tower.D_succ, h0, h1, hdy']
        simp [Tower.sign])
  exact ⟨φ, hφ, hD, (he 0 (by omega)).trans h0⟩

end QTransferData
end ExoticS4.Strict
