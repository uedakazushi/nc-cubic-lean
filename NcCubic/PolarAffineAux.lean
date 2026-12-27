/- Two elementary affine facts: principal neighbourhoods of closed
subsets, and simultaneous clearing of powers of different denominators. -/
module
public import NcCubic.PolarAffineData

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open CommRingCat (ofHom)
open SchemeAut (over projection chartι chartι_projection onChart chartι_transport)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem principal_neighbourhood (J : Ideal A) (U : TopologicalSpace.Opens (PrimeSpectrum A))
    (h : ∀ x : PrimeSpectrum A, J ≤ x.asIdeal → x ∈ U) :
    ∃ b : A, b - 1 ∈ J ∧ ∀ x : PrimeSpectrum A, b ∉ x.asIdeal → x ∈ U := by
  obtain ⟨I,hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp U.2.isClosed_compl
  have htop : I ⊔ J = ⊤ := by
    by_contra hn
    obtain ⟨K,hK,hle⟩ := Ideal.exists_le_maximal _ hn
    let x : PrimeSpectrum A := ⟨K,hK.isPrime⟩
    obtain ⟨h1,h2⟩ := sup_le_iff.mp hle
    have hx : x ∈ U.carrierᶜ := by
      rw [hI]
      exact h1
    exact hx (h x h2)
  have hone : (1 : A) ∈ I ⊔ J := by rw [htop]; trivial
  obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp hone
  refine ⟨b,?_,fun x hn => ?_⟩
  · rw [← he,show b - (b + c) = -c by abel]
    exact J.neg_mem hc
  · by_contra hx
    change x ∈ U.carrierᶜ at hx
    rw [hI] at hx
    exact hn (hx hb)

theorem clear_powers {I K : Type} [Fintype I] [Fintype K] {R : I → Type}
    [(i : I) → CommRing (R i)] (b : ∀ i, R i) (s : ∀ i, K → Localization.Away (b i)) :
    ∃ r : ℕ, ∀ i a, ∃ w : R i, loc (b i) w = loc (b i) (b i) ^ r * s i a := by
  classical
  choose d w hw using fun i a => IsLocalization.Away.surj (b i) (s i a)
  let r := Finset.univ.sup fun ia : I × K => d ia.1 ia.2
  refine ⟨r,fun i a => ⟨b i ^ (r - d i a) * w i a,?_⟩⟩
  have hd : d i a ≤ r := Finset.le_sup (f := fun ia : I × K => d ia.1 ia.2)
    (Finset.mem_univ (i,a))
  rw [map_mul,map_pow]
  have hx : loc (b i) (w i a) = loc (b i) (b i) ^ d i a * s i a := by
    rw [mul_comm]
    exact (hw i a).symm
  rw [hx,← mul_assoc,← pow_add,Nat.sub_add_cancel hd]

end NcCubic.Paper.Moving
