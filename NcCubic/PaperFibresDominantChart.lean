/- Pass from surjectivity on a source open to a principal open of the
target, without assuming that individual block restrictions are smooth. -/
module
public import NcCubic.PaperFibresDominantRatios
public import NcCubic.PaperFibresDominantSubmersion
public import NcCubic.CubicLocus

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Dominant
open MvPolynomial BlockRank Log CubicLocus Filter Topology
variable {K M k m : ℕ} {I : Type} [Fintype I]
    (C : Chart k m I) {p : Base k m → Poly K M} (hp : Graded p)

omit [Fintype I] in
theorem unrestricted {x : Space K M} {h : eval x (p C.pivot) ≠ 0}
    (hs : Function.Surjective (C.projectiveDifferential p hp x h)) :
    Function.Surjective (C.restrictedDifferential 0 p hp x h) := by
  intro z
  obtain ⟨u,hu⟩ := hs z
  obtain ⟨v,rfl⟩ := (ℂ ∙ x).mkQ_surjective u
  have hv : differential (0 : Poly K M) x v = 0 := by simp [differential_apply]
  exact ⟨tangentClass 0 x v hv,hu⟩

/-- For any required property q, keep the representative in the original
good locus. The alternative F = 0 includes projective space itself. -/
theorem general_chart {F : Poly K M} {q : Space K M → Prop}
    (hg : Generically F (fun x => q x ∧ eval x (p C.pivot) ≠ 0))
    (hs : F = 0 ∨ ∀ x, x ≠ 0 → eval x F = 0 → differential F x ≠ 0)
    (hr : ∀ x, x ≠ 0 → eval x F = 0 → q x → ∀ h : eval x (p C.pivot) ≠ 0,
      Function.Surjective (C.restrictedDifferential F p hp x h)) :
    DenseOpen (fun z => ∃ x, x ≠ 0 ∧ eval x F = 0 ∧ q x ∧ eval x (p C.pivot) ≠ 0 ∧
      C.affine p x = z) := by
  obtain ⟨_,D,_,⟨x,hx,hd⟩,hD,_⟩ := hg
  obtain ⟨hx0,hq,hpiv⟩ := hD x hx hd
  have he : F = 0 ∨ differential F x ≠ 0 := hs.imp_right (fun h => h x hx0 hx)
  have hv (y : I → ℂ) :
      ∃ v, differential F x v = 0 ∧ fderiv ℂ (C.affine p) x v = y := by
    obtain ⟨u,hu⟩ := hr x hx0 hx hq hpiv y
    obtain ⟨v,hv,heq⟩ := u.property
    refine ⟨v,hv,?_⟩
    rw [C.fderiv_affine p x v hpiv,
      ← C.projectiveDifferential_mk p hp x hpiv v,heq]
    exact hu
  have hi := level_near (C.analyticAt_affine p x hpiv) hx hd he hv
  have hn : ∀ u, eval u F = 0 → eval u D ≠ 0 → eval u (p C.pivot) ≠ 0 :=
    fun u h₁ h₂ => (hD u h₁ h₂).2.2
  apply (general_ratios F D (p C.pivot) (p ∘ C.slot) C.d (z := C.affine p x) hn hi).mono
  rintro z ⟨u,h₁,h₂,h₃⟩
  obtain ⟨hu,hqu,hpu⟩ := hD u h₁ h₂
  exact ⟨u,hu,h₁,hqu,hpu,h₃⟩

end NcCubic.Paper.Fibres.Dominant
