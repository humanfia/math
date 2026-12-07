import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ControlledRounding
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Ambient
import Submission.Lib.PolygonRounding.RoundFamily

open LeanEval.KnotTheory Function Set Metric Filter MeasureTheory
open Submission.Lib.KnotMotion Submission.Lib.PolygonMotion
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open Submission.Obl.Piccirillo__projectVertexStep
open scoped Topology ContDiff NNReal

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

private theorem compact_domination {X : Type*} [TopologicalSpace X] {D : Set X} (hD : IsCompact D)
    {u v : X → ℝ} (hu : ∀ z, 0 ≤ u z)
    (hl : ∀ z ∈ D, ∃ k : ℝ≥0, ∀ᶠ p in 𝓝 z, v p ≤ k * u p) :
    ∃ k : ℝ≥0, ∀ z ∈ D, v z ≤ k * u z := by
  classical
  choose k hk using fun z : D => hl z z.2
  let U (z : D) := interior {p | v p ≤ k z * u p}
  obtain ⟨S,hS⟩ := hD.elim_finite_subcover U (fun _ => isOpen_interior)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_interior_iff_mem_nhds.mpr (hk ⟨z,hz⟩)⟩)
  refine ⟨S.sup k, fun z hz => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hS hz)
  obtain ⟨hiS,hi⟩ := mem_iUnion.mp hi
  exact (interior_subset hi).trans (mul_le_mul_of_nonneg_right
    (show ((k i : ℝ≥0):ℝ) ≤ S.sup k from NNReal.coe_le_coe.mpr (Finset.le_sup hiS)) (hu z))

private theorem secant_dist {f : ℝ → R3} {L m U}
    (h : ProjectedSecants f L m U) {s t : ℝ} (hs : s ∈ U) (ht : t ∈ U) :
    m * dist s t ≤ ‖L‖ * dist (f s) (f t) := by
  wlog hst : s ≤ t generalizing s t
  · simpa only [dist_comm t s, dist_comm (f t) (f s)] using this ht hs (le_of_not_ge hst)
  rw [dist_comm s t, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst), dist_comm (f s), dist_eq_norm]
  exact ((h _ hs _ ht hst).trans (le_abs_self _)).trans (L.le_opNorm _)

private theorem no_short_period {f : ℝ → R3} (hp : Periodic f period)
    (hi : InjOn f (Ico 0 period)) (s h : ℝ) (hh : |h| < period) (hn : h ≠ 0) :
    f s ≠ f (s+h) := by
  have hh' := abs_lt.mp hh
  by_cases hpos : 0 ≤ h
  · intro he
    have := injOn_shift period_pos hp hi s
      (x₁ := s) (x₂ := s+h) ⟨le_rfl,by linarith [period_pos]⟩ ⟨by linarith,by linarith⟩ he
    exact hn (by linarith)
  · intro he
    have := injOn_shift period_pos hp hi (s+h)
      (x₁ := s) (x₂ := s+h) ⟨by linarith,by linarith⟩ ⟨le_rfl,by linarith [period_pos]⟩ he
    exact hn (by linarith)

/-- A locally Lipschitz periodic displacement is Lipschitz when measured in
chord distance on an embedded curve with locally positive projected secants. -/
theorem chord_control {f v : ℝ → R3} (hc : Continuous f) (hp : Periodic f period)
    (hi : InjOn f (Ico 0 period)) (hvp : Periodic v period) (hv : LocallyLipschitz v)
    (hl : ∀ s, ∃ (L : R3 →L[ℝ] ℝ) (r m : ℝ), 0 < r ∧ 0 < m ∧
      ProjectedSecants f L m (ball s r)) :
    ∃ k : ℝ≥0, ∀ s t, dist (v s) (v t) ≤ k * dist (f s) (f t) := by
  let D := Icc 0 period ×ˢ Icc (-(period/2)) (period/2)
  let d (g : ℝ → R3) (p : ℝ × ℝ) := dist (g p.1) (g (p.1+p.2))
  have cd (g : ℝ → R3) (hg : Continuous g) : Continuous (d g) := by unfold d; fun_prop
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  obtain ⟨k,hk⟩ := compact_domination (u := d f) (v := d v) hD (fun _ => dist_nonneg) (by
    rintro ⟨s,t⟩ hst
    by_cases ht : t = 0
    · subst t
      obtain ⟨L,r,m,hr,hm,hs⟩ := hl s
      obtain ⟨B,U,hU,hB⟩ := hv s
      let W := U ∩ ball s r
      have hW : W ∈ 𝓝 s := inter_mem hU (ball_mem_nhds s hr)
      have hfst : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,0), p.1 ∈ W := continuous_fst.continuousAt hW
      have hadd : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,0), p.1+p.2 ∈ W :=
        (continuous_fst.add continuous_snd).continuousAt (by simpa using hW)
      refine ⟨⟨B*‖L‖/m, by positivity⟩, ?_⟩
      filter_upwards [hfst,hadd] with p h₁ h₂
      have h := mul_le_mul_of_nonneg_left (secant_dist hs h₁.2 h₂.2) (show 0 ≤ (B:ℝ) from B.2)
      refine (hB.dist_le_mul _ h₁.1 _ h₂.1).trans ?_
      change (B:ℝ)*dist p.1 (p.1+p.2) ≤ ((B:ℝ)*‖L‖/m)*dist (f p.1) (f (p.1+p.2))
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      linarith only [h]
    · have hfpos : 0 < d f (s,t) := dist_pos.mpr (no_short_period hp hi s t
          (abs_lt.mpr ⟨by linarith [hst.2.1,period_pos],by linarith [hst.2.2,period_pos]⟩) ht)
      obtain ⟨n,hn⟩ := exists_nat_gt (d v (s,t) / d f (s,t))
      refine ⟨n, ((cd v hv.continuous).continuousAt.eventually_lt
        (continuous_const.mul (cd f hc)).continuousAt ?_).mono (fun _ hh => hh.le)⟩
      exact (div_lt_iff₀ hfpos).mp hn)
  refine ⟨k,fun s t => ?_⟩
  have hpair : Periodic (fun u => (f u, v u)) period := fun u => Prod.ext (hp u) (hvp u)
  obtain ⟨a,ha,hsa⟩ := hpair.exists_mem_Ico₀ period_pos s
  obtain ⟨b,hb,htb⟩ := hpair.exists_mem_Ico period_pos t (a - period/2)
  have hab := hk (a,b-a) ⟨Ico_subset_Icc_self ha, ⟨by linarith [hb.1],by linarith [hb.2]⟩⟩
  rw [(Prod.mk.inj hsa).1,(Prod.mk.inj hsa).2,(Prod.mk.inj htb).1,(Prod.mk.inj htb).2]
  simpa only [d,add_sub_cancel] using hab

/-- Extending a chord-Lipschitz displacement on the curve gives, for every
sufficiently small amplitude, an ambient isotopy with the specified endpoint. -/
theorem ambient_small_curve_displacement {ι : Type*} [Nonempty ι] (f v : ι → R3) (k : ℝ≥0)
    (hk : ∀ s t, dist (v s) (v t) ≤ k * dist (f s) (f t)) :
    ∃ δ > 0, ∀ a : ℝ, |a| < δ → ∃ H : TopAmbientIsotopy,
      ∀ s, H.H 1 (f s) = f s + a • v s := by
  let u (x : R3) := v (invFun f x)
  have huf (s : ι) : u (f s) = v s := by
    apply dist_le_zero.mp
    have h := hk (invFun f (f s)) s
    rwa [invFun_eq (mem_range_self (f := f) s),dist_self,mul_zero] at h
  have hul : LipschitzOnWith k u (range f) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
    simpa only [huf] using hk s t
  obtain ⟨w,hw,hew⟩ := hul.extend_finite_dimension
  let C := lipschitzExtensionConstant R3 * k
  refine ⟨(2*((C:ℝ)+1))⁻¹, by positivity, fun a ha => ?_⟩
  have ha' : |a| * (2*((C:ℝ)+1)) < 1 := (lt_div_iff₀ (by positivity)).mp (by simpa using ha)
  have hsize : |a| * C ≤ (1/2:ℝ) := by nlinarith [abs_nonneg a]
  have hsmall : LipschitzWith (1/2 : ℝ≥0) (fun x => a • w x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_smul₀, Real.norm_eq_abs]
    push_cast
    calc
      _ ≤ |a| * ((C:ℝ) * dist x y) := mul_le_mul_of_nonneg_left (hw.dist_le_mul ..) (abs_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  obtain ⟨H,hH⟩ := ambient_displacement _ hsmall
  refine ⟨H,fun s => ?_⟩
  simpa [← hew (mem_range_self s),huf] using hH 1 (f s)

/-- Small displacements extend all along a straight path of curves. The
endpoint ambient map preserves the full parametrization. -/
theorem ambient_of_increment_bounds {ι : Type*} [Nonempty ι] (F : unitInterval → ι → R3) (v : ι → R3)
    (hinc : ∀ a b s, F b s = F a s + ((b:ℝ) - (a:ℝ)) • v s)
    (hbound : ∀ t, ∃ k : ℝ≥0, ∀ s u, dist (v s) (v u) ≤ k * dist (F t s) (F t u))
    (a b : unitInterval) : ∃ H : TopAmbientIsotopy, ∀ s, H.H 1 (F a s) = F b s := by
  let M (t u : unitInterval) := ∃ H : TopAmbientIsotopy, ∀ s, H.H 1 (F t s) = F u s
  have refl (t : unitInterval) : M t t := ⟨Submission.Lib.PolygonRounding.identityIsotopy, fun _ => rfl⟩
  have trans {t u w} : M t u → M u w → M t w := by
    rintro ⟨G,hG⟩ ⟨H,hH⟩
    exact ⟨Submission.Lib.PolygonRounding.composeIsotopies G H,
      fun s => (congrArg (H.H 1) (hG s)).trans (hH s)⟩
  have symm {t u} : M t u → M u t := by
    rintro ⟨G,hG⟩
    exact ⟨Submission.Lib.PolygonRounding.inverseIsotopy G,
      fun s => (congrArg (G.Hinv 1) (hG s).symm).trans (G.inv_left 1 _)⟩
  have near (t : unitInterval) : ∀ᶠ u in 𝓝 t, M t u := by
    obtain ⟨k,hk⟩ := hbound t
    obtain ⟨δ,hδ,hext⟩ := ambient_small_curve_displacement (F t) v k hk
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (t:ℝ) hδ)] with u hu
    obtain ⟨H,hH⟩ := hext ((u:ℝ)-t) (by simpa only [mem_preimage,mem_ball,Real.dist_eq] using hu)
    exact ⟨H, fun s => (hH s).trans (hinc t u s).symm⟩
  let A := {t | M a t}
  have hop : IsOpen A := isOpen_iff_mem_nhds.mpr fun t ht => (near t).mono fun _ h => trans ht h
  have hco : IsOpen Aᶜ := isOpen_iff_mem_nhds.mpr fun t ht =>
    (near t).mono fun _ h hb => ht (trans hb (symm h))
  exact eq_univ_iff_forall.mp ((show IsClopen A from ⟨isOpen_compl_iff.mp hco,hop⟩).eq_univ ⟨a,refl a⟩) b

theorem locallyLipschitz_regular {f : ℝ → R3} (hf : RegularParameter f) : LocallyLipschitz f := by
  intro s
  obtain ⟨L,r,m,C,hr,_,hC,hs⟩ := hf.bounds s
  refine ⟨⟨C,hC⟩,ball s r,ball_mem_nhds _ hr,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro u hu v hv
  wlog huv : u ≤ v generalizing u v
  · simpa only [dist_comm v u,dist_comm (f v) (f u)] using this v hv u hu (le_of_not_ge huv)
  rw [dist_comm (f u), dist_eq_norm,dist_comm u,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr huv)]
  exact (hs u hu v hv huv).2

/-- A sufficiently narrow rounding is an ambient smooth representative of the
given polygon. The same straight path has a fixed projected coordinate on
each short arc for its entire duration. -/
theorem ambient_controlled_rounding (P : PLKnot) (hP : P.IsSimple) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < r →
      ∃ J : Knot, J.curve = roundedCurve (parameter P) φ ∧ P.HasSmoothRepresentative J ∧
        Continuous (uncurry (roundingPath (parameter P) φ)) ∧
        (∀ t, Periodic (roundingPath (parameter P) φ t) period ∧
          InjOn (roundingPath (parameter P) φ t) (Ico 0 period)) ∧
        ∃ a > 0, ∀ s, ∃ (L : R3 →L[ℝ] ℝ) (m : ℝ), 0 < m ∧
          ∀ t, ProjectedSecants (roundingPath (parameter P) φ t) L m (ball s a) := by
  let f := parameter P
  have hf := regularParameter_of_simple P hP
  obtain ⟨r,hr,hφ⟩ := controlled_rounding hf
  refine ⟨r,hr,fun φ hsmall => ?_⟩
  obtain ⟨⟨J,hJ⟩,hc,hpath,a,ha,hproj⟩ := hφ φ hsmall
  refine ⟨J,hJ,?_,hc,hpath,a,ha,hproj⟩
  let v (s : ℝ) := J.curve s - f s
  have hv : LocallyLipschitz v := by
    intro s
    obtain ⟨C,U,hU,hu⟩ := (J.smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).locallyLipschitz s
    obtain ⟨D,V,hV,hw⟩ := locallyLipschitz_regular hf s
    exact ⟨C+D,U ∩ V,inter_mem hU hV,(hu.mono inter_subset_left).sub (hw.mono inter_subset_right)⟩
  have hvp : Periodic v period := fun s => by simp only [v,f,J.periodic s,hf.per s]
  let F := roundingPath f φ
  obtain ⟨H,hH⟩ := ambient_of_increment_bounds F v (fun t u s => by
    dsimp [F,roundingPath,v,f]; rw [hJ]; module) (fun t =>
      chord_control (hc.uncurry_left t) (hpath t).1 (hpath t).2 hvp hv (fun s => by
        obtain ⟨L,m,hm,h⟩ := hproj s
        exact ⟨L,a,m,ha,hm,h t⟩)) 0 1
  have hfor (s : ℝ) : H.H 1 (f s) = J.curve s := by simpa [F,hJ,f] using hH s
  refine ⟨Submission.Lib.PolygonRounding.inverseIsotopy H, ?_⟩
  rw [← range_polygon_parameter P, ← range_comp]
  exact congrArg range (funext fun s => (congrArg (H.Hinv 1) (hfor s).symm).trans (H.inv_left 1 _))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
