module

public import ExoticS4.Paper.MatchedPin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormDet

/-!
# The link-constituent minor for the candidate knot primes 7 and 13

A specialization of X (3.2)–(3.3), lines 1034–1066. The nine words at X 2086–2095
and 3500–3501 are read on the two link strands, for the positive filling convention.
-/

@[expose] public section

namespace ExoticS4.Spikes.LinkGram

open Matrix ExoticS4.Characters

local notation "SL" => SpecialLinearGroup (Fin 2) (ZMod 37)

/-- The first strand meridian in X 1034. -/
def u : SL := ⟨!![3, 0; 0, 25], by decide⟩

/-- The second strand meridian in X 1034. -/
def v : SL := ⟨!![24, 1; 21, 4], by decide⟩

/-- The peripheral word for the crossing circle (X 1035–1038). -/
theorem peripheral_value : (DoubleTwist.w u v).val = !![30, 7; 15, 6] := by decide

/-- At this point the crossing-circle longitude has distinct eigenvalues (X 1025).
The two positive exponents of X 1038 are twice the candidate primes 7 and 13. -/
theorem candidate_fillings :
    (DoubleTwist.w u v).val.trace ^ 2 ≠ 4 ∧
    (DoubleTwist.w u v) ^ 14 * u = v * (DoubleTwist.w u v) ^ 14 ∧
    (DoubleTwist.w u v) ^ 26 * u = v * (DoubleTwist.w u v) ^ 26 := by decide

/-- The nine words used on the link constituent, indexed in row-major order (X 3500–3501). -/
def word {G : Type*} [Monoid G] (a b : G) (r : Fin 9) : G :=
  a ^ (r.val / 3) * b * a ^ (r.val % 3)

local notation "Mat₂" => Matrix (Fin 2) (Fin 2)

/-- The determinant of the nine projective adjoint trace readings from X 2086–2095. -/
def minor {R : Type*} [CommRing R] (a b : Mat₂ R) : R :=
  (Matrix.of fun i j : Fin 9 => (word a b i * word a b j).trace ^ 2 - 1).det

private abbrev gram : Matrix (Fin 9) (Fin 9) (ZMod 37) :=
  .of fun i j => (word u.val v.val i * word u.val v.val j).trace ^ 2 - 1

private theorem gram_entries : gram =
    !![24, 2, 26, 2, 27, 0, 26, 0, 0;
       2, 27, 0, 26, 0, 0, 20, 25, 26;
       26, 0, 0, 20, 25, 26, 3, 29, 8;
       2, 26, 20, 27, 0, 25, 0, 0, 26;
       27, 0, 25, 0, 0, 26, 25, 26, 26;
       0, 0, 26, 25, 26, 26, 29, 8, 25;
       26, 20, 3, 0, 25, 29, 0, 26, 8;
       0, 25, 29, 0, 26, 8, 26, 26, 25;
       0, 26, 8, 26, 26, 25, 8, 25, 20] := by decide

/-- Exact Gram determinant in the characteristic-37 specialization (X 3490–3501). -/
theorem gram_det : minor u.val v.val = 34 := by
  change gram.det = _
  rw [gram_entries]
  eval_det
  decide

private theorem map_minor {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b : Mat₂ R) :
    f (minor a b) = minor (f.mapMatrix a) (f.mapMatrix b) := by
  simp only [minor, f.map_det]
  apply congrArg Matrix.det
  ext i j
  change f ((word a b i * word a b j).trace ^ 2 - 1) = _
  simp only [of_apply, word, map_sub, map_pow, map_one, AddMonoidHom.map_trace,
    ← RingHom.mapMatrix_apply, map_mul]

-- Integral lifts of the test matrices, used only to witness a nonempty open in SL₂².
private def liftU : SpecialLinearGroup (Fin 2) ℤ := ⟨!![3, 37; -37, -456], by decide⟩

private def liftV : SpecialLinearGroup (Fin 2) ℤ := ⟨!![24, 1; 95, 4], by decide⟩

private theorem lift_minor_ne : minor liftU.val liftV.val ≠ 0 := by
  intro h
  let f := Int.castRingHom (ZMod 37)
  have eq := map_minor f liftU.val liftV.val
  rw [h, map_zero, show (Int.castRingHom (ZMod 37)).mapMatrix liftU.val = u.val by decide,
    show (Int.castRingHom (ZMod 37)).mapMatrix liftV.val = v.val by decide, gram_det] at eq
  exact (by decide : (0 : ZMod 37) ≠ 34) eq

private abbrev Coord (k : Type*) [CommRing k] := MvPolynomial (Fin 2 × Fin 2) k

private noncomputable def variableMatrix {k : Type*} [CommRing k] : Mat₂ (Coord k) :=
  .of fun i j => MvPolynomial.X (i, j)

private def ev {k : Type*} [CommRing k] (a : Mat₂ k) : Coord k →+* k :=
  MvPolynomial.eval (fun ij => a ij.1 ij.2)

private theorem ev_variable {k : Type*} [CommRing k] (a : Mat₂ k) :
    (ev a).mapMatrix variableMatrix = a :=
  Matrix.ext fun _ _ => MvPolynomial.eval_X _

private theorem ev_constant {k : Type*} [CommRing k] (a b : Mat₂ k) :
    (ev a).mapMatrix (MvPolynomial.C.mapMatrix b) = b :=
  Matrix.ext fun _ _ => MvPolynomial.eval_C _

variable {k : Type} [Field k] [CharZero k] {B : BarGroups}

private theorem hit (pin : MatchedPin k B) (i : Fin 2) (P : Coord k)
    (A : SpecialLinearGroup (Fin 2) k) (hne : ev A.val P ≠ 0) :
    ∃ g : B.piece i.castSucc 1, ev (pin.ρ i.castSucc (B.incl i.castSucc 1 g)).val P ≠ 0 :=
  not_forall.mp fun h => hne (pin.dense_constituent i.castSucc 1
    (.inl (Fin.castSucc_ne_last i)) P h A)

/-- At either knot bar, constituent density in X 1156–1157 supplies two link elements whose
nine words have nonzero Gram determinant (X 3500–3501). The regularity field supplies the
distinct-eigenvalue test at the marked link-companion meridian (X 1025, 2130–2138). -/
theorem exists_link_minor (pin : MatchedPin k B) (i : Fin 2) :
    (∃ a b : B.piece i.castSucc 1,
      minor (pin.ρ i.castSucc (B.incl i.castSucc 1 a)).val
        (pin.ρ i.castSucc (B.incl i.castSucc 1 b)).val ≠ 0) ∧
    (pin.ρ i.castSucc (B.gluingMeridian i)).val.trace ^ 2 ≠ 4 := by
  refine ⟨?_, pin.regular_gluing i⟩
  let b₀ : SpecialLinearGroup (Fin 2) k := liftV
  have test : minor (liftU : SpecialLinearGroup (Fin 2) k).val b₀.val ≠ 0 :=
    (map_minor (Int.castRingHom k) liftU.val liftV.val) ▸ Int.cast_ne_zero.mpr lift_minor_ne
  obtain ⟨a, ha⟩ := hit pin i (minor variableMatrix (MvPolynomial.C.mapMatrix b₀.val))
    (liftU : SpecialLinearGroup (Fin 2) k) (by simpa only [map_minor, ev_variable, ev_constant] using test)
  let A := (pin.ρ i.castSucc (B.incl i.castSucc 1 a)).val
  obtain ⟨b, hb⟩ := hit pin i (minor (MvPolynomial.C.mapMatrix A) variableMatrix) b₀
    (by simpa only [map_minor, ev_variable, ev_constant, A] using ha)
  exact ⟨a, b, by simpa only [map_minor, ev_variable, ev_constant, A] using hb⟩

end ExoticS4.Spikes.LinkGram
