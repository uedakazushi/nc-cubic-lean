/- Infinitesimal rigidity over a square-zero extension. The
difference from the identity is a family of relative derivations,
with the quotient rule on intersections of the standard opens. -/
module
public import NcCubic.PaperAutCharts
public import NcCubic.PaperLinearActionTangent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open Equation (readChart readChart_X)
open CommRingCat (ofHom)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A B R S : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing S]

theorem ker_le_map_of_isPushout (e : A →+* B) (l : A →+* R) (k : B →+* S) (g : R →+* S)
    (hp : IsPushout (ofHom e) (ofHom l) (ofHom k) (ofHom g)) (he : Function.Surjective e) :
    RingHom.ker g ≤ (RingHom.ker e).map l := by
  let I := (RingHom.ker e).map l
  have hi : RingHom.ker e ≤ RingHom.ker ((Ideal.Quotient.mk I).comp l) := by
    intro a ha
    exact RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem l ha))
  let q := RingHom.liftOfSurjective e he ⟨_,hi⟩
  have hw : ofHom e ≫ ofHom q = ofHom l ≫ ofHom (Ideal.Quotient.mk I) :=
    CommRingCat.hom_ext (RingHom.liftOfSurjective_comp e he ⟨_,hi⟩)
  intro x hx
  have hm := hp.inr_desc (ofHom q) (ofHom (Ideal.Quotient.mk I)) hw
  have ht : (hp.desc _ _ hw).hom (g x) = Ideal.Quotient.mk I x :=
    DFunLike.congr_fun (congrArg (fun u => u.hom) hm) x
  rw [RingHom.mem_ker.mp hx,map_zero] at ht
  exact Ideal.Quotient.eq_zero_iff_mem.mp ht.symm

theorem surjective_of_squareZero (e : A →+* B) (he : Function.Surjective e)
    (hk : RingHom.ker e ^ 2 = ⊥) : Function.Surjective (Spec.map (ofHom e)) := by
  intro x
  change ∃ y : PrimeSpectrum B, PrimeSpectrum.comap e y = x
  have hp : RingHom.ker e ≤ x.asIdeal := by
    intro a ha
    have hz := Ideal.mul_mem_mul ha ha
    rw [← pow_two,← pow_two,hk,Ideal.mem_bot] at hz
    exact x.isPrime.mem_of_pow_mem 2 (hz.symm ▸ x.asIdeal.zero_mem)
  exact ⟨⟨_,Ideal.map_isPrime_of_surjective he hp⟩,
    PrimeSpectrum.ext ((x.asIdeal.comap_map_of_surjective e he).trans (sup_eq_left.mpr hp))⟩

theorem squareZero_mul (J : Ideal A) (hj : J^2 = ⊥) {p q : A} (hp : p ∈ J) (hq : q ∈ J) :
    p*q = 0 := by
  have h := Ideal.mul_mem_mul hp hq
  rw [← pow_two,hj,Ideal.mem_bot] at h
  exact h

theorem squareZero_map (J : Ideal A) (hj : J^2 = ⊥) (r : A →+* R) : (J.map r)^2 = ⊥ := by
  rw [← Ideal.map_pow,hj,Ideal.map_bot]

theorem ratio_derivation (z w a b c a' b' c' : R) (hz : z*b = w)
    (h : a = b*c) (h' : a' = b'*c') (hs : (b'-b)*(c'-c) = 0) :
    z^2 * (b*(a'-a) - a*(b'-b)) = w^2 * (c'-c) := by
  rw [h,h',← hz]
  linear_combination z^2 * b * hs

variable (F : Equation (n+1) A) (φ : Aut (over F))
  (T : Charts F φ) (J : Ideal A) (hj : J^2 = ⊥)
  (hT : ∀ i p, T.toRing i p - p ∈ J.map (algebraMap A (F.Chart i)))

include hT in
theorem diff_mem (r : Form (n+1) A →+* R) (hr : r F.form = 0)
    (i : Fin (n+1)) (z : Rˣ) (hz : r (X i) = z) (p : F.Chart i) :
    readChart r hr i z hz (T.toRing i p) - readChart r hr i z hz p ∈ J.map (r.comp C) := by
  have h := Ideal.mem_map_of_mem (readChart r hr i z hz) (hT i p)
  have ht : (readChart r hr i z hz).comp (algebraMap A (F.Chart i)) = r.comp C := by
    apply RingHom.ext
    intro a
    change readChart r hr i z hz (F.chart i (C a)) = r (C a)
    rw [Equation.readChart_chart,dilate,eval₂Hom_C]
    rfl
  rwa [Ideal.map_map,ht,map_sub] at h

include hT hj in
theorem diff_overlap :
    LinearAction.Tangent.Overlap F (fun i k => T.toRing i (F.chart i (X k)) - F.chart i (X k)) := by
  intro R _ r hr i j k z w hz hw
  have he := chartι_read F r hr i j z w hz hw
  have hn := squareZero_mul _ (squareZero_map J hj (r.comp C))
    (diff_mem F φ T J hT r hr i z hz (F.chart i (X j)))
    (diff_mem F φ T J hT r hr j w hw (F.chart j (X k)))
  simp only [LinearAction.Tangent.output,map_sub,map_mul]
  exact ratio_derivation (z : R) (w : R) _ _ _ _ _ _ ((readChart_X r hr i z hz j).trans hw)
    (chartι_ratio F i j _ _ he k) (T.ratios r hr i j k z w hz hw) hn

include hT hj in
theorem chart_rigidity [Algebra ℂ A] (hN : 5 ≤ n+1) : φ = 1 := by
  let D : ∀ i, F.Chart i → F.Chart i := fun i p => T.toRing i p - p
  have hv : D = 0 := by
    apply LinearAction.Tangent.vanishing F hN D
    · intro i a
      exact sub_eq_zero.mpr (T.constant i a)
    · intro i p q
      dsimp [D]
      rw [map_add]
      ring
    · intro i p q
      have h := squareZero_mul _ (squareZero_map J hj _) (hT i p) (hT i q)
      dsimp [D]
      rw [map_mul]
      linear_combination h
    · exact diff_overlap F φ T J hj hT
  apply T.eq_one
  intro i p
  exact sub_eq_zero.mp (congrFun (congrFun hv i) p)

theorem squareZero [Algebra ℂ A] (hN : 5 ≤ n+1)
    (G : Equation (n+1) B) (e : A →+* B) (h : G.form = map e F.form)
    (he : Function.Surjective e) (hk : RingHom.ker e ^ 2 = ⊥)
    (hs : change F G e h φ = 1) : φ = 1 := by
  let s := charts F φ (fixes_of_specializes F φ G e h (surjective_of_squareZero e he hk) hs)
  refine chart_rigidity F φ s (RingHom.ker e) hk (fun i p => ?_) hN
  apply ker_le_map_of_isPushout _ _ _ _ (chartPushout F G e h i) he
  exact RingHom.mem_ker.mpr (by rw [map_sub,s.specializes G e h hs,sub_self])

end NcCubic.Paper.SchemeAut
