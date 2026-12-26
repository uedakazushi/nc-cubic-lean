/- Calculation of global sections of O_X(d), d ≥ 3, on the relative
projective hypersurface over every affine base. -/
module
public import NcCubic.PaperFamilyNumerators
public import NcCubic.PaperFamilyChartSeparation
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Equation
open MvPolynomial
universe u
variable {N : ℕ} {A : Type u} [CommRing A] (F : Equation N A)

theorem overlap_power (m d : ℕ) (f : Fin N → Form N A)
    (hf : ∀ i, (f i).IsHomogeneous (m+d))
    (hg : F.Glues d (fun i => F.chart i (f i))) (i j : Fin N) :
    ∃ n : ℕ, F.form ∣ (X i * X j)^n * (X j^m * f i - X i^m * f j) := by
  apply F.power_dvd_of_test
  intro R _ r hr h
  rw [map_mul,IsUnit.mul_iff] at h
  let z := h.1.unit
  let w := h.2.unit
  have hz : r (X i) = z := h.1.unit_spec.symm
  have hw : r (X j) = w := h.2.unit_spec.symm
  have hh := hg r hr i j z w hz hw
  rw [map_sub,map_mul,map_mul,map_pow,map_pow,hz,hw,
    ← readChart_homogeneous r hr i z hz (hf i),← readChart_homogeneous r hr j w hw (hf j),
    pow_add,pow_add,mul_assoc ((z : R)^m),mul_assoc ((w : R)^m),hh,mul_left_comm,sub_self]

theorem common_overlap (m d : ℕ) (f : Fin N → Form N A)
    (hf : ∀ i, (f i).IsHomogeneous (m+d))
    (hg : F.Glues d (fun i => F.chart i (f i))) :
    ∃ (e : ℕ) (g : Fin N → Form N A), (∀ i, (g i).IsHomogeneous (e+d)) ∧
      (∀ i j, F.form ∣ X j ^ e * g i - X i ^ e * g j) ∧
      ∀ i, F.chart i (g i) = F.chart i (f i) := by
  choose v hv using F.overlap_power m d f hf hg
  let n := Finset.univ.sup fun ij : Fin N × Fin N => v ij.1 ij.2
  refine ⟨n+m,fun i => X i^n * f i,fun i => ?_,fun i j => ?_,fun i => ?_⟩
  · have ht := ((isHomogeneous_X A i).pow n).mul (hf i)
    rwa [one_mul,← add_assoc] at ht
  · have hle : v i j ≤ n := Finset.le_sup (f := fun ij : Fin N × Fin N => v ij.1 ij.2)
      (Finset.mem_univ (i,j))
    have he : (X j : Form N A)^(n+m) * (X i^n * f i) - X i^(n+m) * (X j^n * f j) =
        (X i * X j)^n * (X j^m * f i - X i^m * f j) := by rw [mul_pow,pow_add,pow_add]; ring
    rw [he]
    exact (hv i j).trans (mul_dvd_mul_right (pow_dvd_pow _ hle) _)
  · rw [map_mul,map_pow,F.chart_self,one_pow,one_mul]

theorem section_surjective (hN : 3 ≤ N) (d : ℕ) (hd : 3 ≤ d)
    (s : ∀ i, F.Chart i) (hs : F.Glues d s) :
    ∃ p : Form N A, p.IsHomogeneous d ∧ ∀ i, F.chart i p = s i := by
  obtain ⟨m,f,hf,he⟩ := F.chart_numerators s d
  obtain ⟨e,g,hg,hh,he'⟩ := F.common_overlap m d f hf (by simp only [he]; exact hs)
  obtain ⟨p,hp,hp'⟩ := homogeneous_glue F hN e d hd g hg hh
  refine ⟨p,hp,fun i => ?_⟩
  have ht := F.chart_eq_zero_of_dvd i (hp' i)
  rw [map_sub,map_mul,map_pow,F.chart_self,one_pow,one_mul,he',he,sub_eq_zero] at ht
  exact ht.symm

end NcCubic.Paper.Family.Equation
