/- Recognition of rank two on the given smooth cubic, by evaluating
the actual structure-sheaf bracket on all regular functions. -/
module
public import NcCubic.GenericExtension

@[expose] public noncomputable section
namespace NcCubic.Paper.Generic
open Module AlgebraicGeometry CategoryTheory Geometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart
open ChartEvaluation BracketRank CubicLocus
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 1000000

theorem meet {σ : Type} {F : MvPolynomial σ ℂ} {p q : (σ → ℂ) → Prop}
    (hp : Generically F p) (hq : Generically F q) :
    ∃ x, eval x F = 0 ∧ x ≠ 0 ∧ p x ∧ q x := by
  obtain ⟨d,D,_,_,hp,hd⟩ := hp
  obtain ⟨e,E,_,⟨x,hx,he⟩,hq,_⟩ := hq
  by_contra h
  obtain ⟨r,hr⟩ := hd E fun y hy hy' => by
    by_contra hh
    exact h ⟨y,hy,(hp y hy hy').1,(hp y hy hy').2,(hq y hy hh).2⟩
  exact he (by rw [hr,map_mul,hx,zero_mul])

variable {n : ℕ} {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    [Smooth (ι ≫ projToSpecCoeff ℂ n)]
    (hN : 5 ≤ n+1) (F : CubicPolynomial (n+1)) (hne : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hi : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {F})
local notation "g" => ι ≫ projToSpecCoeff ℂ n
local notation "realize" => hypersurfaceExteriorBivectorEquiv ι hN F hne hF hi

def Rank (π : AlgebraicBivector g) (r : ℕ) : Prop :=
  Generically F (fun z => ∀ (i : Fin (n+1)) (hz : z i ≠ 0) (hx : eval z F = 0),
    HasRank (hypersurfacePairing F hF ι hi (algebraicBivectorBracket g π) hz hx) r)

omit [Smooth (ι ≫ projToSpecCoeff ℂ n)] in
theorem unique (π : AlgebraicBivector g) {r s : ℕ}
    (hr : Rank ι F hF hi π r) (hs : Rank ι F hF hi π s) : r = s := by
  obtain ⟨z,hz,h0,ha,hb⟩ := meet hr hs
  obtain ⟨i,h⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp h0
  exact rank_unique _ (ha i h hz) (hb i h hz)

omit [Smooth (ι ≫ projToSpecCoeff ℂ n)] in
theorem of_display {π : AlgebraicBivector g} {D : BlockData F}
    (hd : NormalDisplay ι F hF hi π D) : Rank ι F hF hi π (2*D.k) := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := hd
  exact h.mono fun _ _ _ hx i hz => (hx.2 i hz).2

variable (x : ⋀[ℂ]^3 (CoordinateSpace (n+1))) (hx : x ≠ 0)
include hx in
theorem jacobi_iff : BivectorSatisfiesJacobi g (realize x) ↔
    HasBlockNormalForm F (exteriorTrivectorEquiv (n+1) x) := by
  have h : exteriorTrivectorEquiv (n+1) x ≠ 0 :=
    (map_ne_zero_iff _ (exteriorTrivectorEquiv _).injective).mpr hx
  rw [← standardBracketJacobi_iff_blockNormalForm ι hN F hne _ h hF hi]
  have hr := hypersurfaceExteriorBivectorEquiv_standardRepresentative ι hN F hne hF hi x
  unfold BivectorSatisfiesJacobi
  rw [bracket_ext _ _ hr]

include hx in
theorem rank_two_iff :
    (BivectorSatisfiesJacobi g (realize x) ∧ Rank ι F hF hi (realize x) 2) ↔
    ∃ v : Fin 3 → CoordinateSpace (n+1), x = exteriorPower.ιMulti ℂ 3 v := by
  have hr := hypersurfaceExteriorBivectorEquiv_standardRepresentative ι hN F hne hF hi x
  constructor
  · rintro ⟨hj,h2⟩
    obtain ⟨D,he⟩ := BlockData.of_form ((jacobi_iff ι hN F hne hF hi x hx).mp hj)
    have hd := normalDisplay_of_standard ι hN F hne hF hi _ hj D (he ▸ hr)
    have hk := unique ι F hF hi _ (of_display ι F hF hi hd) h2
    have h1 : D.k = 1 := by omega
    have hvol : x = D.volume := (exteriorTrivectorEquiv _).injective he
    let s : Fin D.k := ⟨0,D.positive⟩
    refine ⟨fun i => D.basis (.inl (s,i)),?_⟩
    rw [hvol,BlockData.volume,Finset.sum_eq_single s]
    · intro t _ ht
      exact (ht (Fin.ext (by omega))).elim
    · simp
  · rintro ⟨v,hv⟩
    obtain ⟨D,hk,hd⟩ := one_block hF (by omega) v (hv ▸ hx)
    have he : exteriorTrivectorEquiv (n+1) x = D.tensor := by
      rw [BlockData.tensor,hd,hv]
    have hj := (jacobi_iff ι hN F hne hF hi x hx).mpr (he.symm ▸ D.form)
    have hr' := of_display ι F hF hi (normalDisplay_of_standard ι hN F hne hF hi _ hj D (he ▸ hr))
    exact ⟨hj,by simpa [hk] using hr'⟩

end NcCubic.Paper.Generic
