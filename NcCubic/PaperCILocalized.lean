/- Descending the quadratic Poisson bracket to the quotient of the
structure sheaf on every positive homogeneous basic open. -/
module
public import NcCubic.PaperCIKernel
public import NcCubic.PaperCINumerator
public import NcCubic.Geometry.HomogeneousSectionBracket

@[expose] public noncomputable section
namespace NcCubic.Paper.CIJacobian
open AlgebraicGeometry LowTwist Geometry HomogeneousBasic MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {r n d : ℕ} {Z : Variety r n}

def ratio (i j : Idx r) : chart (X i) :=
  HomogeneousLocalization.Away.mk (Gr r) (isHomogeneous_X ℂ i) 1
    (X j) (show X j ∈ Gr r (1 • (1:ℕ)) from isHomogeneous_X ℂ j)

theorem ratio_clears (i j : Idx r) : Clears (ratio i j) 1 (X j) := by
  unfold Clears
  change _ * Localization.mk (X j) (⟨X i ^ 1, ⟨1,rfl⟩⟩ : Submonoid.powers (X i : S r)) = _
  rw [Localization.mk_eq_mk',mul_comm,← map_pow]
  exact IsLocalization.mk'_spec _ _ _

namespace Solution
variable (P : Solution Z) {h : S r} (hh : h.IsHomogeneous d) (hd : 0 < d)

abbrev sections := HomogeneousSections.bracket P.q P.hom hd hh

theorem kernel_test {u v : ℕ} {a b : S r} (hu : 0 < u) (hv : 0 < v)
    (ha : a.IsHomogeneous (u*d)) (hb : b.IsHomogeneous (v*d))
    (x y : CIJacobian.chart h) (hx : Clears x u a) (hy : Clears y v b) :
    P.sections hh hd (homogeneousSectionsEquiv hh hd x) (homogeneousSectionsEquiv hh hd y) ∈
      RingHom.ker (pull Z h) ↔ ∃ k : ℕ,
        h ^ k * bracketNumerator P.q h a b u v ∈ Z.ideal.toIdeal := by
  rw [sections,HomogeneousSections.bracket_equiv]
  refine cleared_kernel Z hh hd _ _ _
    (bracketNumerator_homogeneous P.q P.hom hd hu hv hh ha hb) ?_
  rw [Clears,bracket_val]
  exact bracket_cleared P.q hu hv x.val y.val hx hy

theorem kernel_stable (s t : Γ(ProjectiveAmbient r,basic h))
    (ht : t ∈ RingHom.ker (pull Z h)) :
    P.sections hh hd s t ∈ RingHom.ker (pull Z h) := by
  obtain ⟨x,rfl⟩ := (homogeneousSectionsEquiv hh hd).surjective s
  obtain ⟨y,rfl⟩ := (homogeneousSectionsEquiv hh hd).surjective t
  obtain ⟨u,a,hu,ha,hx⟩ := exists_positive_rep hh x
  obtain ⟨v,b,hv,hb,hy⟩ := exists_positive_rep hh y
  obtain ⟨m,hm⟩ := (cleared_kernel Z hh hd y v b hb hy).mp ht
  have hb' : (h^m * b).IsHomogeneous ((m+v)*d) := by
    rw [add_mul,mul_comm m d]
    exact (hh.pow m).mul hb
  apply (P.kernel_test hh hd hu (by omega : 0 < m+v) ha hb' x y hx
    (Clears.more hy m)).mpr
  exact ⟨0,by rw [pow_zero,one_mul]; exact P.numerator_mem _ _ _ _ _ hm⟩

theorem kernel_nonzero :
    P.sections (isHomogeneous_X ℂ P.a) Nat.one_pos
        (homogeneousSectionsEquiv (isHomogeneous_X ℂ P.a) Nat.one_pos (ratio P.a P.j))
        (homogeneousSectionsEquiv (isHomogeneous_X ℂ P.a) Nat.one_pos (ratio P.a P.k)) ∉ RingHom.ker (pull Z (X P.a)) := by
  intro h
  obtain ⟨m,hm⟩ := (P.kernel_test (isHomogeneous_X ℂ P.a) Nat.one_pos
    Nat.one_pos Nat.one_pos (isHomogeneous_X ℂ P.j) (isHomogeneous_X ℂ P.k)
    _ _ (ratio_clears _ _) (ratio_clears _ _)).mp h
  have he := RingHom.mem_ker.mp (P.x.vanish hm)
  rw [map_mul,map_pow,eval_X] at he
  exact mul_ne_zero (pow_ne_zero _ P.chart) P.numerator_nonzero he

end Solution
end NcCubic.Paper.CIJacobian
