/- A projective matrix chart containing the entire complex stabilizer:
avoid finitely many hyperplanes. -/
module
public import NcCubic.PaperFixedEtale
import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public noncomputable section
namespace NcCubic.Paper.ProjectiveAut
open Family MvPolynomial
variable {N : ℕ} {K : Type*} [Field K] [Algebra ℂ K]

theorem exists_coordinate (hN : 0 < N) (g : GLN N K) :
    ∃ i j, measure (coordinate i j) g.val ≠ 0 := by
  by_contra! h
  have he : g.val = 0 := by
    ext i j
    exact (measure_coordinate i j _).symm.trans (h i j)
  have h1 := g.val_inv
  rw [he,zero_mul] at h1
  have hd := congrArg (fun M : Matrix (Fin N) (Fin N) K => M ⟨0,hN⟩ ⟨0,hN⟩) h1
  simp at hd

variable {A : Type*} [CommRing A] [Algebra ℂ A]

theorem exists_normalized (F : Equation N A) (L : Functional N) (g : Change N A)
    (hg : g ∈ stabilizer F) (hL : IsUnit (measure L g.1.val)) :
    ∃ (u : Aˣ) (k : Normalized F L), k.val = g * Change.center N u := by
  obtain ⟨u,hu⟩ := hL
  refine ⟨u⁻¹,⟨_,(stabilizer F).mul_mem hg (center_mem F u⁻¹),?_⟩,rfl⟩
  change measure L (g.1 * scalar N u⁻¹).val = 1
  rw [measure_scalar,← hu,Units.inv_mul]

theorem exists_on_chart (F : Equation N K) (hN : 0 < N) (g : Change N K)
    (hg : g ∈ stabilizer F) :
    ∃ (i j : Fin N) (u : Kˣ) (k : Normalized F (coordinate i j)),
      k.val = g * Change.center N u := by
  obtain ⟨i,j,h⟩ := exists_coordinate hN g.1
  exact ⟨i,j,exists_normalized F _ g hg (isUnit_iff_ne_zero.mpr h)⟩

theorem avoid (hN : 0 < N) {ι : Type*} [Finite ι] (g : ι → GLN N ℂ) :
    ∃ L : Functional N, ∀ i, measure L (g i).val ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  let P (i : ι) : MvPolynomial (Fin N × Fin N) ℂ :=
    ∑ a, ∑ b, X (a,b) * C ((g i).val a b)
  have he (x : Fin N × Fin N → ℂ) (i : ι) :
      eval x (P i) = measure (fun a b => x (a,b)) (g i).val := by
    simp [P,measure]
  have hp (i : ι) : P i ≠ 0 := by
    obtain ⟨a,b,h⟩ := exists_coordinate hN (g i)
    intro hh
    apply h
    rw [← he (fun p => coordinate a b p.1 p.2) i,hh,map_zero]
  by_contra! h
  apply Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ Finset.univ) => hp i)
  apply MvPolynomial.funext
  intro x
  obtain ⟨i,hi⟩ := h (fun a b => x (a,b))
  rw [map_prod,map_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ i) ((he x i).trans hi)

variable (F : Equation N ℂ)

abbrev Charts := Σ i : Fin N, Σ j : Fin N, Normalized F (coordinate i j)

theorem finite_charts : Finite (Charts F) := by
  have (i j : Fin N) : Finite (Normalized F (coordinate i j)) :=
    Slice.finite_isom F F _
  infer_instance

theorem finite_group (hN : 0 < N) : Finite (group F) := by
  have := finite_charts F
  refine Finite.of_surjective (fun k : Charts F => forget _ F k.2.2) ?_
  rintro ⟨p,g,hg,rfl⟩
  obtain ⟨i,j,u,k,hk⟩ := exists_on_chart F hN g hg
  refine ⟨⟨i,j,k⟩,Subtype.ext ?_⟩
  change project k.val = project g
  rw [hk,map_mul,project_center,mul_one]

theorem exists_gauge (hN : 0 < N) :
    ∃ L : Functional N, ∀ g ∈ stabilizer F, measure L g.1.val ≠ 0 := by
  have := finite_charts F
  obtain ⟨L,hL⟩ := avoid hN (fun k : Charts F => k.2.2.val.1)
  refine ⟨L,fun g hg he => ?_⟩
  obtain ⟨i,j,u,k,hk⟩ := exists_on_chart F hN g hg
  apply hL ⟨i,j,k⟩
  change measure L k.val.1.val = 0
  rw [hk]
  change measure L (g.1 * scalar N u).val = 0
  rw [measure_scalar,he,mul_zero]

end NcCubic.Paper.ProjectiveAut
