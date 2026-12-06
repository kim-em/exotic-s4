import ExoticS4.Paper.Manifold.SatelliteLink
import ExoticS4.Paper.MatchedPin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormDet

/-!
# The link-constituent minor for the candidate knot primes 7 and 13

A specialization of X (3.2)–(3.3), lines 1034–1066. The nine words at X 2086–2095
and 3500–3501 are read on the two link strands in the marked satellite presentation.
-/

namespace ExoticS4.Spikes.LinkGram

open Matrix ExoticS4.Characters

local notation "SL" => SpecialLinearGroup (Fin 2) (ZMod 41)

/-- The first strand meridian in X 1034. -/
def u : SL := ⟨!![2, 0; 0, 21], by decide⟩

/-- The second strand at the bar with index zero (prime 7) or one (prime 13), X 1034. -/
def v (i : Fin 2) : SL :=
  ![⟨!![13, 1; 6, 10], by decide⟩, ⟨!![22, 1; 21, 1], by decide⟩] i

/-- Generator images in X 1009–1014. Undoing the sign gives μ_J = −λ_J^(-2p). -/
def images (i : Fin 2) : Fin 3 → SL :=
  let meridians : Fin 2 → SL :=
    ![⟨!![24, 33; 23, 18], by decide⟩, ⟨!![30, 10; 15, 31], by decide⟩]
  ![u, v i, meridians i]

open ExoticS4.KnotBar.Satellite

/-- The two representations of the marked link presentation from X 926–958, 1009–1014. -/
def linkRep (i : Fin 2) : LinkGroup →* SL :=
  PresentedGroup.toGroup (f := images i) (by
    rintro _ (rfl | rfl)
    all_goals simp only [linkRelatorOne, linkRelatorTwo, linkTwistWord, map_mul, map_inv,
      map_pow, FreeGroup.lift_apply_of]
    all_goals fin_cases i <;> decide)

private theorem linkRep_gen (i : Fin 2) (j : Fin 3) :
    linkRep i (PresentedGroup.of j) = images i j := by simp [linkRep]

/-- Matrices on both marked tori (X 953–961, 1015–1026) give the two longitude
coefficients via X (3.5). Each crossing-circle longitude has trace square different from four. -/
theorem peripheral_values (i : Fin 2) :
    let W := linkRep i LinkGroup.lJ
    let L := linkRep i LinkGroup.lD
    W.val.trace = (![8, 22] : Fin 2 → ZMod 41) i ∧ W.val.trace ^ 2 ≠ 4 ∧
      (linkRep i LinkGroup.mJ) = -(W ^ (![(-14 : ℤ), -26] i)) ∧
      L.val.trace ^ 2 - 4 = (![39, 31] : Fin 2 → ZMod 41) i * (u.val.trace ^ 2 - 4) := by
  simp only [LinkGroup.lJ, LinkGroup.lD, LinkGroup.c, LinkGroup.u, LinkGroup.v, LinkGroup.mJ,
    map_mul, map_inv, map_pow, linkRep_gen]
  fin_cases i <;> decide +kernel

/-- The nine words used on the link constituent, indexed in row-major order (X 3500–3501). -/
def word {G : Type*} [Monoid G] (a b : G) (r : Fin 9) : G :=
  a ^ (r.val / 3) * b * a ^ (r.val % 3)

local notation "Mat₂" => Matrix (Fin 2) (Fin 2)

/-- The determinant of the nine projective adjoint trace readings from X 2086–2095. -/
def minor {R : Type*} [CommRing R] (a b : Mat₂ R) : R :=
  (Matrix.of fun i j : Fin 9 => (word a b i * word a b j).trace ^ 2 - 1).det

private abbrev gram : Matrix (Fin 9) (Fin 9) (ZMod 41) :=
  .of fun i j => (word u.val (v 0).val i * word u.val (v 0).val j).trace ^ 2 - 1

private theorem gram_entries : gram =
    !![35, 7, 39, 7, 9, 35, 39, 35, 35;
       7, 9, 35, 39, 35, 35, 39, 0, 39;
       39, 35, 35, 39, 0, 39, 7, 20, 15;
       7, 39, 39, 9, 35, 0, 35, 35, 39;
       9, 35, 0, 35, 35, 39, 0, 39, 8;
       35, 35, 39, 0, 39, 8, 20, 15, 32;
       39, 39, 7, 35, 0, 20, 35, 39, 15;
       35, 0, 20, 35, 39, 15, 39, 8, 32;
       35, 39, 15, 39, 8, 32, 15, 32, 17] := by decide

/-- Exact Gram determinant in the characteristic-41 specialization (X 3490–3501). -/
theorem gram_det : minor u.val (v 0).val = 5 := by
  change gram.det = _
  rw [gram_entries]
  eval_det
  decide

/-- The certificate reads each product of nine strand words in the link vertex itself
(X 2086–2095, 3500–3501), with the signed prime-7 representation. -/
theorem link_word_det :
    minor (linkRep 0 LinkGroup.u).val (linkRep 0 LinkGroup.v).val = 5 := by
  simpa only [LinkGroup.u, LinkGroup.v, linkRep_gen] using
    (show minor (images 0 0).val (images 0 1).val = 5 from gram_det)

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
private def liftU : SpecialLinearGroup (Fin 2) ℤ := ⟨!![2, 41; -41, -840], by decide⟩

private def liftV : SpecialLinearGroup (Fin 2) ℤ := ⟨!![13, 1; 129, 10], by decide⟩

private theorem lift_minor_ne : minor liftU.val liftV.val ≠ 0 := by
  intro h
  let f := Int.castRingHom (ZMod 41)
  have eq := map_minor f liftU.val liftV.val
  rw [h, map_zero, show (Int.castRingHom (ZMod 41)).mapMatrix liftU.val = u.val by decide,
    show (Int.castRingHom (ZMod 41)).mapMatrix liftV.val = (v 0).val by decide, gram_det] at eq
  exact (by decide : (0 : ZMod 41) ≠ 5) eq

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
    (liftU : SpecialLinearGroup (Fin 2) k)
    (by simpa only [map_minor, ev_variable, ev_constant] using test)
  let A := (pin.ρ i.castSucc (B.incl i.castSucc 1 a)).val
  obtain ⟨b, hb⟩ := hit pin i (minor (MvPolynomial.C.mapMatrix A) variableMatrix) b₀
    (by simpa only [map_minor, ev_variable, ev_constant, A] using ha)
  exact ⟨a, b, by simpa only [map_minor, ev_variable, ev_constant, A] using hb⟩

end ExoticS4.Spikes.LinkGram
