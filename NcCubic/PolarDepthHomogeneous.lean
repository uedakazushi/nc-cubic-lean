/- Homogeneous calculation in a principal quotient. -/
module
public import NcCubic.PolarDepthInterface
public import NcCubic.Geometry.HomogeneousDivision

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar.Formal
open MvPolynomial Geometry
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} {f p q u : S N} {d e k l : ℕ}

theorem mono {g : S N} (h : f ∣ g) (he : red g p = red g q) :
    red f p = red f q := by
  rw [← sub_eq_zero,← map_sub,zero_iff] at he ⊢
  exact h.trans he

theorem restrict (h : l ≤ k) (he : red (f^k) p = red (f^k) q) :
    red (f^l) p = red (f^l) q :=
  mono (pow_dvd_pow f h) he

theorem reduce (h : 0 < k) (he : red (f^k) p = red (f^k) q) :
    red f p = red f q :=
  mono (dvd_pow_self f h.ne') he

theorem next (he : p-q = f^k*u) (hu : red f u = 0) :
    red (f^(k+1)) p = red (f^(k+1)) q := by
  rw [← sub_eq_zero,← map_sub,zero_iff,he,pow_succ]
  exact mul_dvd_mul_left _ ((zero_iff f u).mp hu)

theorem component (hf : f.IsHomogeneous d) (he : red f p = red f q) (e : ℕ) :
    red f (homogeneousComponent e p) = red f (homogeneousComponent e q) := by
  have hm : p-q ∈ (CanonicalHypersurface.equationIdeal f hf).toIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change red f (p-q) = 0
    rw [map_sub,he,sub_self]
  have h := homogeneousComponent_mem_of_mem
    (CanonicalHypersurface.equationIdeal f hf).isHomogeneous hm e
  rw [map_sub] at h
  rw [← sub_eq_zero,← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h

theorem hom (p : S N) (e : ℕ) : (homogeneousComponent e p).IsHomogeneous e :=
  (mem_homogeneousSubmodule e _).mp (homogeneousComponent_mem _ _)

theorem homogeneous_quotient (hf : f.IsHomogeneous d) (hp : p.IsHomogeneous e)
    (hle : d ≤ e) (h : red f p = 0) :
    ∃ v : S N, v.IsHomogeneous (e-d) ∧ p = f*v := by
  obtain ⟨u,hu⟩ := (zero_iff f p).mp h
  refine ⟨_,hom u (e-d),?_⟩
  have hc := congrArg (homogeneousComponent (d + (e-d))) hu
  rw [homogeneousComponent_mul_homogeneous_left _ hf,Nat.add_sub_of_le hle,
    homogeneousComponent_eq_self hp] at hc
  exact hc

theorem exact_of_short (hf : f.IsHomogeneous d) (hp : p.IsHomogeneous e)
    (hlt : e < d) (h : red f p = 0) : p = 0 := by
  by_contra hne
  obtain ⟨u,hu⟩ := (zero_iff f p).mp h
  rw [hu] at hne
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hne
  have h := hp.totalDegree_le
  rw [hu,totalDegree_mul_of_isDomain h1 h2,hf.totalDegree h1] at h
  omega

end NcCubic.Paper.Polar.Formal
