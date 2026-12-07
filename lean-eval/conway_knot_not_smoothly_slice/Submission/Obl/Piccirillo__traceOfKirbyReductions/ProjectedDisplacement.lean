import Submission.Obl.Piccirillo__traceOfKirbyReductions.Clocks
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Ambient

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Filter Metric LeanEval.KnotTheory
open Submission.Lib.ProjectedCurveSmoothing Submission.Obl.Piccirillo__projectVertexStep
open scoped Topology unitInterval NNReal

noncomputable section

private theorem projected_chord {f : ℝ → R3} {S : Set ℝ} {L : R3 →L[ℝ] ℝ} {m : ℝ}
    (hm : 0 < m) (bd : ProjectionBound f S L m) {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) :
    dist u v ≤ (‖L‖/m) * dist (f u) (f v) := by
  wlog le : u ≤ v generalizing u v
  · rw [dist_comm u v,dist_comm (f u)]
    exact this hv hu (le_of_not_ge le)
  have e := bd u hu v hv le
  have upper : L (f v-f u) ≤ ‖L‖ * dist (f u) (f v) :=
    (le_abs_self _).trans (by simpa only [dist_comm (f u),dist_eq_norm,Real.norm_eq_abs] using L.le_opNorm (f v-f u))
  rw [div_mul_eq_mul_div,le_div_iff₀ hm,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr le)]
  linarith

/-- Periodic locally Lipschitz vectors on a projected embedded circle extend
to one Lipschitz vector field in the ambient space. -/
theorem extend_projected_displacement {f e : ℝ → R3} (cont : Continuous f)
    (per : Periodic f period) (inj : InjOn f (Ico 0 period))
    (lower : ∀ s ∈ Ico 0 period, ∃ r > 0, ∃ m > 0, ∃ L, ProjectionBound f (ball s r) L m)
    (eper : Periodic e period) (lip : LocallyLipschitz e) :
    ∃ (D : R3 → R3) (C : ℝ≥0), LipschitzWith C D ∧ ∀ s, D (f s) = e s := by
  let c : ℝ → AddCircle period := (↑)
  have surj : Surjective c := QuotientAddGroup.mk_surjective
  have emb := periodEmbedding cont per inj
  have ranges : range per.lift = range f := by rw [← surj.range_comp per.lift]; rfl
  have mapN (s : ℝ) : map f (𝓝 s) = 𝓝[range f] (f s) := by
    change map (per.lift ∘ c) (𝓝 s) = _
    rw [← Filter.map_map,show map c (𝓝 s) = 𝓝 (c s) from QuotientAddGroup.isOpenMap_coe.map_nhds_eq
      (QuotientAddGroup.isQuotientMap_mk _).continuous.continuousAt,emb.map_nhds_eq,ranges]
    rfl
  let V (x : R3) := e (invFun f x)
  have act (s : ℝ) : V (f s) = e s := by
    have eq : per.lift (c (invFun f (f s))) = per.lift (c s) := invFun_eq (mem_range_self s)
    exact congrArg eper.lift (emb.injective eq)
  have lc : LocallyLipschitzOn (range f) V := by
    rintro _ ⟨s,rfl⟩
    obtain ⟨a,ha,eq⟩ := per.exists_mem_Ico₀ (mul_pos two_pos Real.pi_pos) s
    rw [eq]
    obtain ⟨r,hr,m,hm,L,bd⟩ := lower a ha
    obtain ⟨C,U,hU,ls⟩ := lip a
    let O := U ∩ ball a r
    have nh : f '' O ∈ 𝓝[range f] (f a) :=
      mapN a ▸ image_mem_map (inter_mem hU (ball_mem_nhds a hr))
    refine ⟨_,f '' O,nh,LipschitzOnWith.of_dist_le' (K := (C:ℝ)*(‖L‖/m)) ?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [act,act,mul_assoc]
    exact (ls.dist_le_mul x hx.1 y hy.1).trans
      (mul_le_mul_of_nonneg_left (projected_chord hm bd hx.2 hy.2) C.coe_nonneg)
  have ck : IsCompact (range f) := by
    rw [← per.image_Icc (mul_pos two_pos Real.pi_pos) 0]
    exact isCompact_Icc.image cont
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact ck lc
  obtain ⟨D,hd,agree⟩ := hK.extend_finite_dimension
  exact ⟨D,_,hd,fun s => (agree (mem_range_self s)).symm.trans (act s)⟩

theorem regular_locally_lipschitz {f : ℝ → R3} (reg : RegularParameter f) : LocallyLipschitz f := by
  intro s
  obtain ⟨_,r,_,C,hr,_,hc,bd⟩ := reg.bounds s
  refine ⟨_,ball s r,ball_mem_nhds s hr,LipschitzOnWith.of_dist_le' (K := C) ?_⟩
  intro x hx y hy
  wlog h : x ≤ y generalizing x y
  · rw [dist_comm (f x),dist_comm x y]; exact this y hy x hx (le_of_not_ge h)
  rw [dist_comm (f x),dist_eq_norm,dist_comm x y,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
  exact (bd _ hx _ hy h).2

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
