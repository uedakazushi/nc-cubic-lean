/- Homogeneous lifts to a common degree of the numerators and
denominators of a relative projective map. The input is just a finite
collection of sections on the standard charts of the source. -/
module
public import NcCubic.PaperFamilyNumerators

@[expose] public noncomputable section
namespace NcCubic.Paper.Family.Equation
open MvPolynomial
variable {N : ℕ} {A : Type*} [CommRing A] (F : Equation N A)

/-- Every sufficiently large degree works on each individual chart. -/
theorem homogenize (i : Fin N) (b : F.Chart i) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ P : Form N A, P.IsHomogeneous d ∧ F.chart i P = b := by
  obtain ⟨p,rfl⟩ := F.chart_surjective i b
  exact ⟨p.totalDegree,fun d hd =>
    ⟨homogenizeAt i d p,homogenizeAt_degree i d p hd,F.chart_homogenizeAt i d p⟩⟩

/-- A common degree can be prescribed from below for any finite family,
including the empty family. -/
theorem homogenize_many {ι : Type*} [Fintype ι]
    (i : ι → Fin N) (s : ∀ j, F.Chart (i j)) (l : ℕ) :
    ∃ (d : ℕ) (P : ι → Form N A), l ≤ d ∧
      (∀ j, (P j).IsHomogeneous d) ∧ ∀ j, F.chart (i j) (P j) = s j := by
  choose m hm using fun j => F.homogenize (i j) (s j)
  let d := max l (Finset.univ.sup m)
  have h (j : ι) : m j ≤ d :=
    (Finset.le_sup (f := m) (Finset.mem_univ j)).trans (le_max_right _ _)
  choose P hp he using fun j => hm j d (h j)
  exact ⟨d,P,le_max_left _ _,hp,he⟩

theorem homogenize_family (s : ∀ i, Fin N → F.Chart i) (t : ∀ i, F.Chart i) :
    ∃ (d : ℕ) (W : Fin N → Fin N → Form N A) (H : Fin N → Form N A),
      2 ≤ d ∧ (∀ i a, (W i a).IsHomogeneous d) ∧ (∀ i, (H i).IsHomogeneous d) ∧
      (∀ i a, F.chart i (W i a) = s i a) ∧ ∀ i, F.chart i (H i) = t i := by
  let v : ∀ j : Fin N × Option (Fin N), F.Chart j.1 :=
    fun j => j.2.elim (t j.1) (s j.1)
  obtain ⟨d,P,hd,hp,he⟩ := F.homogenize_many Prod.fst v 2
  exact ⟨d,fun i a => P (i,some a),fun i => P (i,none),hd,
    fun i a => hp (i,some a),fun i => hp (i,none),
    fun i a => he (i,some a),fun i => he (i,none)⟩

end NcCubic.Paper.Family.Equation
