import Submission.Lib.CliffordEven.Square

/-! # Smooth extension from a closed triangle

Normalized squares cover the triangle. A positive denominator, equal
to the sum of squares on the unit sphere, avoids a singularity at the
origin. Pull back, then factor a square in each of the three variables. -/
open Set
open scoped ContDiff
open Submission.Lib.CliffordEven.Seeley (evenFactorization)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__closedOfPhysicalEstimates.Simplex

abbrev Triple := ℝ × ℝ × ℝ

theorem cycle {F : Triple → ℝ} (hf : ContDiff ℝ ∞ F) :
    ∃ W : Triple → ℝ, ContDiff ℝ ∞ W ∧ ∀ a b c : ℝ,
      W (b,c,a^2) = (F (a,b,c) + F (-a,b,c)) / 2 := by
  let A := fun z : Triple => (F z + F (-z.1,z.2)) / 2
  have ha : ContDiff ℝ ∞ A := by unfold A; fun_prop
  obtain ⟨v,hv,he⟩ := evenFactorization A ha (by intro a b c; simp [A,add_comm])
  exact ⟨fun z => v (z.2.2,z.1,z.2.1),by fun_prop,fun a b c => (he a b c).symm⟩

def square (z : Triple) : Triple := (z.1^2,z.2.1^2,z.2.2^2)

theorem factor {F : Triple → ℝ} (hf : ContDiff ℝ ∞ (F ∘ square)) :
    ∃ W : Triple → ℝ, ContDiff ℝ ∞ W ∧ ∀ z : Triple, W (square z) = F (square z) := by
  obtain ⟨A,ha,he⟩ := cycle hf
  obtain ⟨B,hb,hv⟩ := cycle ha
  obtain ⟨W,hw,hu⟩ := cycle hb
  refine ⟨W,hw,?_⟩
  rintro ⟨a,b,c⟩
  change W (a^2,b^2,c^2) = _
  rw [hu,hv,hv,he,he,he,he]
  simp only [Function.comp_apply,square,neg_sq]
  ring

abbrev Plane := ℝ × ℝ
def triangle := {z : Plane | |z.2| ≤ z.1 ∧ z.1 ≤ 1}

def total (p : Triple) := p.1 + p.2.1 + p.2.2
def scale (p : Triple) := total p + expNegInvGlue (1 - total p)
def project (p : Triple) : Plane := ((p.1+p.2.1)/scale p,(p.1-p.2.1)/scale p)
def embed (z : Plane) : Triple := ((z.1+z.2)/2,(z.1-z.2)/2,1-z.1)

theorem scale_pos (z : Triple) : 0 < scale (square z) := by
  unfold scale
  have ht : 0 ≤ total (square z) := by unfold total square; dsimp only; positivity
  rcases lt_or_ge (total (square z)) 1 with h|h
  · exact add_pos_of_nonneg_of_pos ht (expNegInvGlue.pos_of_pos (sub_pos.mpr h))
  exact add_pos_of_pos_of_nonneg (zero_lt_one.trans_le h) (expNegInvGlue.nonneg _)

theorem project_mem (z : Triple) : project (square z) ∈ triangle := by
  have hs := scale_pos z
  change |(z.1^2-z.2.1^2)/scale (square z)| ≤ (z.1^2+z.2.1^2)/scale (square z) ∧
    (z.1^2+z.2.1^2)/scale (square z) ≤ 1
  rw [abs_div,abs_of_pos hs,div_le_div_iff_of_pos_right hs,div_le_one hs]
  constructor
  · exact abs_le.mpr ⟨by linarith [sq_nonneg z.1],by linarith [sq_nonneg z.2.1]⟩
  · have hu := expNegInvGlue.nonneg (1 - total (square z))
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) hu

theorem project_smooth : ContDiff ℝ ∞ (project ∘ square) := by
  have ht : ContDiff ℝ ∞ (total ∘ square) := by unfold total square; fun_prop
  have hs : ContDiff ℝ ∞ (scale ∘ square) :=
    ht.add (expNegInvGlue.contDiff.comp (contDiff_const.sub ht))
  have h₁ : ContDiff ℝ ∞ (fun z : Triple => z.1^2+z.2.1^2) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun z : Triple => z.1^2-z.2.1^2) := by fun_prop
  exact (h₁.div hs (fun z => (scale_pos z).ne')).prodMk (h₂.div hs (fun z => (scale_pos z).ne'))

theorem project_embed (z : Plane) : project (embed z) = z := by
  have hs : scale (embed z) = 1 := by
    rw [scale,show total (embed z) = 1 by unfold total embed; dsimp; ring]
    simp [expNegInvGlue.zero_of_nonpos]
  rw [project,hs]
  ext <;> simp [embed] <;> ring

theorem extend {f : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f triangle) :
    ∃ F : Plane → ℝ, ContDiff ℝ ∞ F ∧ EqOn F f triangle := by
  have hs : ContDiff ℝ ∞ ((f ∘ project) ∘ square) :=
    contDiffOn_univ.mp (hf.comp project_smooth.contDiffOn (fun z _ => project_mem z))
  obtain ⟨W,hw,he⟩ := factor hs
  refine ⟨W ∘ embed,hw.comp (by unfold embed; fun_prop),?_⟩
  intro z hz
  have ht : ∃ p, square p = embed z := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hz.1
    refine ⟨(√((z.1+z.2)/2),√((z.1-z.2)/2),√(1-z.1)),?_⟩
    simp only [square,embed,Real.sq_sqrt (show 0 ≤ (z.1+z.2)/2 by linarith),
      Real.sq_sqrt (show 0 ≤ (z.1-z.2)/2 by linarith),Real.sq_sqrt (sub_nonneg.mpr hz.2)]
  obtain ⟨p,hp⟩ := ht
  simpa only [hp,Function.comp_apply,project_embed] using he p

theorem interval {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 1)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ EqOn F f (Icc 0 1) := by
  obtain ⟨F,hF,he⟩ := extend (hf.comp contDiff_fst.contDiffOn
    (fun z hz => ⟨(abs_nonneg z.2).trans hz.1,hz.2⟩))
  exact ⟨fun r => F (r,0),hF.comp₂ contDiff_id contDiff_const,
    fun r hr => he (show (r,0) ∈ triangle from ⟨by simpa using hr.1,hr.2⟩)⟩

end Submission.Obl.Clifford__closedOfPhysicalEstimates.Simplex
