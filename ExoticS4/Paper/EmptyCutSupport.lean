module

public import ExoticS4.Lib.Strict.TraceQuantumSupport
public import ExoticS4.Lib.Lasagna.KhovanovVacuum
public import ExoticS4.Lib.Gluing.Theory

/-!
# The quantum degree of the marked zero-foot trace

C3 specifies a quasi-fully-faithful comparison of the small zero-endpoint disk
with the reduced empty foam. It controls every word in that disk's full
diagonal trace (X 4342–4343).
-/

@[expose] public noncomputable section

namespace ExoticS4

open DGCat Strict

/-- Every quantum degree other than zero vanishes in the signed zero-foot trace,
including the positive-length terms (X 4342–4343). -/
theorem FunctorialGl2Theory.zeroFootTrace_support {k : Type} [Field k]
    (T : FunctorialGl2Theory k) (h q : ℤ) (hq : q ≠ 0) :
    (Trace.complex (Bimodule.diagonal (T.disk 0))).Hdeg h q = ⊥ := by
  apply Trace.diagonal_quantum_zero _ h q hq
  intro a b i j hj
  apply GComplex.hdeg_eq_bot_of_injective (T.vacuumComparison.map a b)
    (T.vacuum_fullyFaithful a b).1
  change T.vacuumComplex.Hdeg i j = ⊥
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨v, hv, hd, rfl⟩ := T.vacuumComplex.exists_cls_of_mem_Hdeg hx
  have keep : T.vacuumComplex.HProj (i, j) (T.vacuumComplex.cls v hv) =
      T.vacuumComplex.cls v hv :=
    (T.vacuumComplex.HProj_cls _ _ _).trans (T.vacuumComplex.cls_congr _ _
      (T.vacuumComplex.proj_of_mem _ hd))
  obtain ⟨t, ht⟩ := T.vacuumClass_spans (T.vacuumComplex.cls v hv)
  have mem := T.vacuumComplex.HProj_of_mem_ne (p := (i, j)) (r := (0, 0))
    (fun e => hj (congrArg Prod.snd e).symm) (T.vacuumComplex.Hdeg 0 0 |>.smul_mem t
      T.vacuumClass_mem_Hdeg)
  exact keep.symm.trans (ht ▸ mem)

end ExoticS4
