/- The single chart chosen over the complex numbers also trivializes
the lift on all test rings, including non-reduced ones. -/
module
public import NcCubic.PaperFixedGauge

@[expose] public noncomputable section
namespace NcCubic.Paper.ProjectiveAut
open Family MvPolynomial
variable {N : ℕ} {K : Type*} [Field K] [Algebra ℂ K]

theorem factors {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra.IsFiniteSplit ℂ R]
    (f : R →ₐ[ℂ] K) : ∃ g : R →ₐ[ℂ] ℂ, f = (Algebra.ofId ℂ K).comp g := by
  let p : PrimeSpectrum R := ⟨RingHom.ker f,RingHom.ker_isPrime _⟩
  obtain ⟨g,hg⟩ := (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum ℂ R).surjective p
  have hk : RingHom.ker g = RingHom.ker f := congrArg PrimeSpectrum.asIdeal hg
  refine ⟨g,AlgHom.ext fun r => ?_⟩
  have hx : r - algebraMap ℂ R (g r) ∈ RingHom.ker g :=
    RingHom.mem_ker.mpr (by simp)
  rw [hk,RingHom.mem_ker,map_sub,f.commutes] at hx
  exact sub_eq_zero.mp hx

variable (F : Equation N ℂ) (L : Functional N)
  (hL : ∀ g ∈ stabilizer F, measure L g.1.val ≠ 0)

include hL in
theorem measure_ne (hN : 0 < N) (g : Change N K)
    (hg : g ∈ stabilizer (F.base (algebraMap ℂ K))) : measure L g.1.val ≠ 0 := by
  obtain ⟨i,j,u,k,hk⟩ := exists_on_chart _ hN g hg
  let M := coordinate i j
  have := Slice.etale F F M
  obtain ⟨x,hx⟩ := (Slice.pointsEquiv F F M (A := K)).surjective k
  obtain ⟨y,hy⟩ := factors x
  let z := Slice.point F F M y
  have hz : z.val ∈ stabilizer F := by
    have hw : z.val ∈ stabilizer (F.base (algebraMap ℂ ℂ)) := z.property.1
    exact (congrArg stabilizer (Slice.base_id F)) ▸ hw
  have he : Change.base (algebraMap ℂ K) z.val = g * Change.center N u := by
    refine (Slice.point_comp F F M y (Algebra.ofId ℂ K)).symm.trans ?_
    rw [← hy]
    exact (congrArg Subtype.val hx).trans hk
  have hn := (algebraMap ℂ K).injective.ne (hL z.val hz)
  rw [map_zero] at hn
  have h : measure L (Change.base (algebraMap ℂ K) z.val).1.val ≠ 0 :=
    (measure_base L (Algebra.ofId ℂ K) z.val.1.val).trans_ne hn
  rw [he] at h
  change measure L (g.1 * scalar N u).val ≠ 0 at h
  rw [measure_scalar] at h
  exact right_ne_zero_of_mul h

variable {A : Type*} [CommRing A] [Algebra ℂ A]

include hL in
theorem measure_unit (hN : 0 < N) (g : Change N A)
    (hg : g ∈ stabilizer (F.base (algebraMap ℂ A))) :
    IsUnit (measure L g.1.val) := by
  by_contra hn
  obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal _
    (mt Ideal.span_singleton_eq_top.mp hn)
  let := Ideal.Quotient.field I
  let f := Ideal.Quotient.mkₐ ℂ I
  have h : Change.base f.toRingHom g ∈ stabilizer (F.base (algebraMap ℂ (A ⧸ I))) := by
    have hw := base_mem _ f.toRingHom hg
    have he : (F.base (algebraMap ℂ A)).base f.toRingHom = F.base (algebraMap ℂ (A ⧸ I)) := by
      apply Equation.ext
      simp only [Equation.base,map_map]
      rfl
    rwa [he] at hw
  apply measure_ne F L hL hN _ h
  refine (measure_base L f g.1.val).trans ?_
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span rfl))

include hL in
theorem forget_bijective (hN : 0 < N) (A : Type*) [CommRing A] [Algebra ℂ A] :
    Function.Bijective (forget L (F.base (algebraMap ℂ A))) := by
  refine ⟨forget_injective _ _ hN,?_⟩
  rintro ⟨p,g,hg,rfl⟩
  obtain ⟨u,k,hk⟩ := exists_normalized _ L g hg (measure_unit F L hL hN g hg)
  refine ⟨k,Subtype.ext ?_⟩
  change project k.val = project g
  rw [hk,map_mul,project_center,mul_one]

end NcCubic.Paper.ProjectiveAut
