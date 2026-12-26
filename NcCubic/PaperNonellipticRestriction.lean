/- Identification of both canonical planes in the ambient space. We
also exhibit a nonzero gradient zero in every coordinate system on the
singular plane, precluding a change to two smooth plane cubics. -/
module

public import NcCubic.PaperNonellipticIntrinsic
public import NcCubic.PaperNonellipticCurves
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace NcCubic.Paper.Nonelliptic
open MvPolynomial Module Kind

abbrev TripleFrame := Fin 3 → CoordinateSpace 7

def axes (s : Fin 2) : TripleFrame := fun i => Pi.single (position.symm (.inl (s,i))) 1

def onPlane (v : TripleFrame) (j : Index) : CubicPolynomial 3 :=
  ∑ i, C (v i j) * X i

def restriction (ε : Kind) (v : TripleFrame) : CubicPolynomial 3 :=
  aeval (onPlane v) (cubic ε)

def axesPlane (s : Fin 2) := Submodule.span ℂ (Set.range (axes s))

theorem blockSpace_scaled (w : Fin 2 → ℂ) (hw : ∀ s, w s ≠ 0) (s : Fin 2) :
    blockSpace (scaledBasis w hw) s = axesPlane s := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change scaledBasis w hw (.inl (s,i)) ∈ axesPlane s
    rw [scaledBasis_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff_of_isUnit _ (weights_unit w hw (.inl (s,i)))]
    exact Submodule.subset_span ⟨i,scaledBasis_apply w hw _⟩

theorem restriction_axes (ε : Kind) (s : Fin 2) :
    restriction ε (axes s) = if s = 0 then singular ε else fermat := by
  cases ε <;> fin_cases s <;>
    simp [restriction, cubic, coord, singular, singularPart, fermat, onPlane, Fin.sum_univ_three,
      axes, position, Pi.single_apply]

theorem plane_no_center (x : CoordinateSpace 7) (hx : x ∈ axesPlane 0) : x 6 = 0 := by
  have h : axesPlane 0 ≤ LinearMap.ker (coordinateCovector 6) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> simp [axes, coordinateCovector, position]
  exact h hx

theorem singular_persists (ε : Kind) (v : TripleFrame)
    (hv : Submodule.span ℂ (Set.range v) = axesPlane 0) :
    ¬HasIsolatedGradientZero (restriction ε v) := by
  let e : CoordinateSpace 7 := Pi.single 0 1
  have he : e ∈ Submodule.span ℂ (Set.range v) := by
    rw [hv]
    exact Submodule.subset_span ⟨0,rfl⟩
  obtain ⟨z,hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp he
  have hn : z ≠ 0 := by
    intro h0
    have := congrFun hz 0
    simp [e,h0] at this
  have h6 (i : Fin 3) : v i 6 = 0 := by
    apply plane_no_center
    rw [← hv]
    exact Submodule.subset_span ⟨i,rfl⟩
  have eh (j : Index) : eval z (onPlane v j) = e j := by
    simp only [onPlane, map_sum, map_mul, eval_C, eval_X, ← hz, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hc : (aeval z).comp (aeval (onPlane v)) = aeval e := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, aeval_X, aeval_X, aeval_eq_eval, eh]
  have hp (j : Index) (i : Fin 3) : pderiv i (onPlane v j) = C (v i j) := by
    simp [onPlane, pderiv_X, Pi.single_apply]
  intro hi
  apply hn
  apply hi z
  intro i
  rw [restriction, pderiv_aeval, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_mul, hp, eval_C, ← aeval_eq_eval, ← AlgHom.comp_apply, hc, aeval_eq_eval,
    eval_pderiv_cubic]
  cases ε <;> fin_cases j <;> simp [partials,e,h6]

/-- Coordinate-free uniqueness specialized to the nonelliptic planes;
the final clause quantifies over every adapted coordinate system. -/
theorem intrinsic_planes (ε : Kind) (w : Fin 2 → ℂ) (hw : ∀ s, w s ≠ 0)
    {k m : ℕ} (b : Basis (BlockIndex k m) ℂ (CoordinateSpace 7))
    (hb : HasBlockTrivector (member w) b) :
    k = 2 ∧ Set.range (blockSpace b) = Set.range axesPlane ∧
      ∃ s, ¬HasIsolatedGradientZero (restriction ε fun i => b (.inl (s,i))) := by
  obtain ⟨hk,he⟩ := intrinsic (member_block w hw) hb
  rw [funext (blockSpace_scaled w hw)] at he
  obtain ⟨s,hs⟩ : ∃ s, blockSpace b s = axesPlane 0 :=
    show axesPlane 0 ∈ Set.range (blockSpace b) from he ▸ Set.mem_range_self 0
  exact ⟨hk.symm,he.symm,s,singular_persists ε _ hs⟩

end NcCubic.Paper.Nonelliptic
