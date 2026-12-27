/- Infinitesimal projective coordinate changes on a moving cubic.
Only the quotient rule on overlaps is needed. The variation of the
defining polynomial may be nonzero. -/
module
public import NcCubic.PaperLinearActionTangent
public import NcCubic.PaperFamilyNaturality
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open Family MvPolynomial
open LinearAction.Tangent (Entries Overlap output glues lift)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 450000

variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B] (F : Equation N A)

theorem short_degree {p : Form N A} {d : ℕ} (hd : d < 3)
    (hp : p.IsHomogeneous d) (h : F.form ∣ p) : p = 0 := by
  obtain ⟨q,hq⟩ := h
  apply MvPolynomial.ext
  intro m
  change p.coeff m = 0
  by_cases hm : m.degree = d
  · rw [hq,coeff_mul]
    apply Finset.sum_eq_zero
    intro s hs
    have he := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hs)
    rw [map_add] at he
    rw [F.homogeneous.coeff_eq_zero (show s.1.degree ≠ 3 by omega),zero_mul]
  · exact hp.coeff_eq_zero hm

/-- A cubic Euler wedge vanishing on the hypersurface is zero as a
polynomial. Its constant quotient would have zero wedge with the
universal vector, so differentiation in an unused variable detects it. -/
theorem wedge_zero (hN : 4 ≤ N) (q : Pair N A)
    (hd : ∀ i j, (q i j).IsHomogeneous 2)
    (hw : ∀ i j k, F.form ∣ Family.eulerWedge2 q i j k) : Family.eulerWedge2 q = 0 := by
  choose T hT using hw
  have ht (i j k : Fin N) : (T i j k).IsHomogeneous 0 := by
    apply F.degree_of_mul (by omega)
    rw [← hT]
    exact (((isHomogeneous_X A i).mul (hd j k)).sub
      ((isHomogeneous_X A j).mul (hd i k))).add ((isHomogeneous_X A k).mul (hd i j))
  have hz (r i j k : Fin N) : pderiv r (T i j k) = 0 := by
    have he : C ((T i j k).coeff 0) = T i j k := by
      rw [← homogeneousComponent_zero,homogeneousComponent_eq_self (ht i j k)]
    rw [← he,pderiv_C]
  funext i j k
  have hn : ({i,j,k} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    have h1 := Finset.card_insert_le i ({j,k} : Finset (Fin N))
    have h2 := Finset.card_insert_le j ({k} : Finset (Fin N))
    rw [Finset.card_singleton] at h2
    omega
  obtain ⟨r,-,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hn
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hr
  have he : Family.eulerWedge3 T r i j k = 0 := by
    apply F.mul_injective (by omega)
    simp only [Family.eulerWedge3,mul_zero,mul_sub,mul_add,mul_left_comm F.form (X _),← hT]
    simp only [Family.eulerWedge2]
    ring
  have h0 : T i j k = 0 := by
    have hs := congrArg (pderiv r) he
    simpa [Family.eulerWedge3,pderiv_mul,hz,pderiv_X,Pi.single_apply,hr.1,hr.2.1,hr.2.2,
      Ne.symm hr.1,Ne.symm hr.2.1,Ne.symm hr.2.2] using hs
  rw [hT,h0,mul_zero]
  rfl

/-- The quotient rule makes the minors of the chart displacements
global sections of degree two. Their lifts to the cone are unique. -/
theorem quadrics (hN : 4 ≤ N) (D : Entries F) (h : Overlap F D) :
    ∃ q : Pair N A, (∀ i j, (q i j).IsHomogeneous 2) ∧
      (∀ i j, q j i = -q i j) ∧ Family.eulerWedge2 q = 0 ∧
      ∀ i a b, F.chart i (q a b) = output F D i a b := by
  choose q hd he using fun a b => lift F (by omega) 2 _ (glues F D h a b)
  refine ⟨q,hd,?_,?_,fun i a b => he a b i⟩
  · intro i j
    apply sub_eq_zero.mp
    have hh := (hd j i).sub (hd i j).neg
    apply short_degree F (by decide : 2 < 3) hh
    rw [F.dvd_iff_chart (by omega) hh]
    intro a
    simp only [map_sub,map_neg,he,output]
    ring
  · apply wedge_zero F hN q hd
    intro a b c
    have hm : (Family.eulerWedge2 q a b c).IsHomogeneous 3 :=
      (((isHomogeneous_X A a).mul (hd b c)).sub
        ((isHomogeneous_X A b).mul (hd a c))).add ((isHomogeneous_X A c).mul (hd a b))
    rw [F.dvd_iff_chart (by omega) hm]
    intro i
    simp only [Family.eulerWedge2,map_sub,map_add,map_mul,he,output]
    ring

theorem quadrics_base_zero (hN : 2 ≤ N) (D : Entries F)
    (q : Pair N A) (hd : ∀ i j, (q i j).IsHomogeneous 2)
    (he : ∀ i a b, F.chart i (q a b) = output F D i a b)
    (e : A →+* B) (hD : ∀ i j, F.baseChart e i (D i j) = 0) (a b : Fin N) :
    map e (q a b) = 0 := by
  have hh := (hd a b).map e
  apply short_degree (F.base e) (by decide : 2 < 3) hh
  rw [(F.base e).dvd_iff_chart hN hh]
  intro i
  rw [← F.baseChart_chart,he,output,map_sub,map_mul,map_mul,hD,hD,mul_zero,mul_zero,sub_zero]

/-- Explicit primitive of the quadratic minors, specializing to zero
whenever all the chart displacements specialize to zero. -/
theorem displacement [Algebra ℂ A] (hN : 4 ≤ N) (D : Entries F)
    (h0 : ∀ i, D i i = 0) (h : Overlap F D) (e : A →+* B)
    (hD : ∀ i j, F.baseChart e i (D i j) = 0) :
    ∃ M : Matrix (Fin N) (Fin N) A, M.map e = 0 ∧
      ∀ i j, D i j = F.chart i (linearForm M j) -
        F.chart i (X j) * F.chart i (linearForm M i) := by
  obtain ⟨q,hd,hs,hw,he⟩ := quadrics F hN D h
  have hm := quadrics_base_zero F (by omega) D q hd he e hD
  obtain ⟨u,hu⟩ := (nat_unit (A := A) N (by omega)).exists_left_inv
  have hu' : C u * (N : Form N A) = 1 := by simpa using congrArg C hu
  let L := fun i => C u * Family.divergence2 q i
  have hl (i : Fin N) : (L i).IsHomogeneous 1 :=
    (IsHomogeneous.sum _ _ _ (fun j _ => (hd j i).pderiv)).C_mul _
  have hL (i : Fin N) : map e (L i) = 0 := by
    simp only [L,Family.divergence2,map_mul,map_sum,← pderiv_map,hm,map_zero,
      Finset.sum_const_zero,mul_zero]
  have hq (i j : Fin N) : q i j = Family.eulerWedge1 L i j := by
    have hv : (N : Form N A) * q i j = Family.eulerWedge1 (Family.divergence2 q) i j := by
      have hv := Family.divergence3_eulerWedge2 q hs hd i j
      rw [hw,nsmul_eq_mul] at hv
      exact sub_eq_zero.mp (by simpa only [Family.divergence3,Pi.zero_apply,map_zero,
        Finset.sum_const_zero] using hv.symm)
    calc
      _ = C u * ((N : Form N A) * q i j) := by rw [← mul_assoc,hu',one_mul]
      _ = _ := by rw [hv]; simp only [L,Family.eulerWedge1]; ring
  let M := Matrix.of (fun i j => (pderiv j (L i)).coeff 0)
  have hmL (i : Fin N) : linearForm M i = L i := by
    calc
      _ = ∑ j, X j * pderiv j (L i) := by
        apply Finset.sum_congr rfl
        intro j _
        have hp : (pderiv j (L i)).IsHomogeneous 0 := (hl i).pderiv
        dsimp only [M,Matrix.of_apply]
        rw [mul_comm,← homogeneousComponent_zero,homogeneousComponent_eq_self hp]
      _ = L i := by simpa using (hl i).sum_X_mul_pderiv
  refine ⟨M,?_,?_⟩
  · apply Matrix.ext
    intro i j
    change e ((pderiv j (L i)).coeff 0) = 0
    rw [← coeff_map,← pderiv_map,hL,map_zero (pderiv j)]
    rfl
  · intro i j
    have hx := he i i j
    rw [hq,Family.eulerWedge1,map_sub,map_mul,map_mul,output,F.chart_self,
      h0,one_mul,one_mul,mul_zero,sub_zero] at hx
    rw [hmL,hmL]
    exact hx.symm

end NcCubic.Paper.Moving
