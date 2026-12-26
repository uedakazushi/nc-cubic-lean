/- On every projective coordinate chart the rank zero ideal is exactly the
intersection of the critical ideal with the ideals of the elliptic curves. -/
module

public import NcCubic.PaperSupportZero
public import NcCubic.PaperSupportDisjoint

@[expose] public noncomputable section
namespace NcCubic.Paper.DegeneracySupport
open MvPolynomial AlgebraicGeometry Degeneracy
open BlockRank (Potentials)
open PlaneGradient (total total_homogeneous)
open CriticalCover (SmoothPlanes allGrad)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ} {f : Potentials k m} (h : SmoothPlanes f) (a : BlockIndex k m)

theorem elliptic_radial (s : Fin k) :
    elliptic h s = cut (outside {s}) (outside_degree {s} (m := m)) ⊔
      cut (fun _ : Unit => radial (partials (total f)) X s)
        (fun _ => radial_degree (total_homogeneous f h.1) s) := by
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top chart Degeneracy.cover
  intro a
  apply eq_of_forall_ge_iff
  intro J
  rw [chart_elliptic, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply,
    sup_le_iff, chart_cut, chart_cut]
  simp only [map_radial, forall_const]
  constructor
  · rintro ⟨hu,hx,hp⟩
    refine ⟨?_,hp⟩
    rintro (⟨⟨t,ht⟩,i⟩ | j)
    · exact hx t (by simpa using ht) i
    · exact hu j
  · rintro ⟨ho,hp⟩
    exact ⟨fun j => ho (.inr j),fun t ht i => ho (.inl (⟨t,by simpa⟩,i)),hp⟩

def gradientSpan (f : Potentials k m) (s : Fin k) :=
  Ideal.span (Set.range fun i => normalize a (allGrad f (s,i)))

theorem delta_chart :
    (delta h).ideal (chart a) = ⨆ s, gradientSpan a f s := by
  rw [delta,cut_chart]
  apply le_antisymm
  · rw [Ideal.span_le,Set.range_subset_iff]
    rintro ⟨s,i⟩
    exact (le_iSup (gradientSpan a f) s) (Ideal.subset_span ⟨i,rfl⟩)
  · refine iSup_le fun s => ?_
    rw [gradientSpan,Ideal.span_le,Set.range_subset_iff]
    exact fun i => Ideal.subset_span ⟨(s,i),rfl⟩

theorem span_mul_le {R ι κ : Type} [CommRing R] {v : ι → R} {w : κ → R} {I : Ideal R}
    (hv : ∀ i j, v i * w j ∈ I) : Ideal.span (Set.range v) * Ideal.span (Set.range w) ≤ I := by
  rw [Ideal.span_mul_span,Ideal.span_le]
  rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  exact hv i j

theorem gradient_mul_elliptic (s : Fin k) :
    gradientSpan a f s * (elliptic h s).ideal (chart a) ≤ (degeneration h 0).ideal (chart a) := by
  let D := (degeneration h 0).ideal (chart a)
  obtain ⟨hu,hx,hp⟩ := (chart_deg_zero h a D).mp le_rfl
  rw [elliptic_radial, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply,
    gradientSpan, cut_chart, cut_chart, Ideal.mul_sup]
  refine sup_le (span_mul_le ?_) (span_mul_le ?_)
  · intro i j
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, mul_comm]
    rcases j with ⟨⟨t,ht⟩,l⟩ | j
    · exact hx t l s (Ne.symm (by simpa using ht)) i
    · exact hu j s i
  · intro i _
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul]
    change _ * test a D (radial (partials (total f)) X s) = 0
    rw [map_radial, hp, mul_zero]

def curves := ⨅ s, elliptic h s

theorem deg_zero_chart :
    (degeneration h 0).ideal (chart a) =
      (delta h).ideal (chart a) ⊓ (curves h).ideal (chart a) := by
  rw [curves, Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  refine le_antisymm (le_inf (deg_le_delta h a) (le_iInf (deg_le_elliptic h a))) ?_
  have hc (s : Fin k) :
      (delta h).ideal (chart a) ⊔ (elliptic h s).ideal (chart a) = ⊤ :=
    congrArg (fun I : (space k m).IdealSheafData => I.ideal (chart a)) (disjoint_delta h s)
  have he : (delta h).ideal (chart a) ⊔ (⨅ s, (elliptic h s).ideal (chart a)) = ⊤ := by
    simpa using (Ideal.sup_iInf_eq_top (s := Finset.univ)
      (J := fun s => (elliptic h s).ideal (chart a)) (I := (delta h).ideal (chart a))
      (fun i _ => hc i))
  rw [← Ideal.mul_eq_inf_of_coprime he, delta_chart, Ideal.iSup_mul]
  exact iSup_le fun s => (Ideal.mul_mono le_rfl (iInf_le _ s)).trans
    (gradient_mul_elliptic h a s)

theorem deg_zero : degeneration h 0 = delta h ⊓ curves h := by
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top chart Degeneracy.cover
  exact deg_zero_chart h

theorem restricted_zero :
    hypersurface h ⊔ degeneration h 0 = residual h ⊓ curves h := by
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top chart Degeneracy.cover
  intro a
  change (hypersurface h).ideal (chart a) ⊔ (degeneration h 0).ideal (chart a) =
    ((hypersurface h).ideal (chart a) ⊔ (delta h).ideal (chart a)) ⊓ (curves h).ideal (chart a)
  rw [deg_zero_chart, sup_inf_assoc_of_le]
  rw [curves, Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  exact le_iInf (hyp_le_elliptic h a)

end NcCubic.Paper.DegeneracySupport
