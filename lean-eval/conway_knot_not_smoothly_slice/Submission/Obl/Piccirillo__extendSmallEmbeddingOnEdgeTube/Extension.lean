import Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube.Grid

noncomputable section
namespace Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
open Set Metric Filter Topology Function Change

private theorem residual_fixed {a b : Change E} {x} (ha : a.At x x) (hb : b.At x x)
    (h : Same b a x) : Same (a.trans b.symm) refl x := by
  apply same_of_forward (ha.trans hb.symm) (refl_at _) _
  filter_upwards [h.1,hb.leftInv] with p he hi
  change b.g p.1 (a.f p.1 p.2) = p.2
  rwa [← he]

private theorem compose_match {a b v : Change E} {x} (ha : a.At x x) (hb : b.At x x)
    (hv : v.At x x) (h : Same v (a.trans b.symm) x) : Same (v.trans b) a x := by
  apply same_of_forward (hv.trans hb) ha
  filter_upwards [h.1,ha.toLim.eventually hb.rightInv] with p he hi
  change b.f p.1 (v.f p.1 p.2) = a.f p.1 p.2
  rw [he]; exact hi

def covered (T : Finset Cell) : Set E := ⋃ c ∈ T, c.carrier

theorem compact_covered (T : Finset Cell) : IsCompact (covered T) :=
  T.finite_toSet.isCompact_biUnion (fun c _ => c.compact_carrier)

/-- Remove a cell of maximal dimension, realize the remaining complex, and
correct the residual chart across the removed cell. The correction is
supported off the whole preceding complex. -/
private theorem extend_cells (a : Change E) {O : Set E} (ho : IsOpen O) (ha : ∀ x ∈ O, a.At x x)
    (T : Finset Cell) (hO : ∀ c ∈ T, c.carrier ⊆ O)
    (hface : ∀ c ∈ T, ∀ x ∈ c.carrier, x ∉ c.middle →
      ∃ b ∈ T, b.dim < c.dim ∧ x ∈ b.carrier) : Extends a (covered T) univ := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|hT
    · exact ⟨refl,∅,isCompact_empty,empty_subset _,refl_at,fun _ _ _ => ⟨rfl,rfl⟩,by simp [covered]⟩
    obtain ⟨c,hc,hmax⟩ := T.exists_max_image Cell.dim hT
    let B := T.erase c
    have hB : B ⊂ T := Finset.erase_ssubset hc
    obtain ⟨b,L,hL,-,br,bf,ba⟩ := ih B hB (fun d hd => hO d (hB.le hd)) (by
      intro d hd x hx hn
      obtain ⟨f,hf,hdim,hx⟩ := hface d (hB.le hd) x hx hn
      have ne : f ≠ c := fun eq => ((eq ▸ hdim).not_ge (hmax d (hB.le hd)))
      exact ⟨f,Finset.mem_erase.mpr ⟨ne,hf⟩,hdim,hx⟩)
    let P := covered B
    let w := a.trans b.symm
    have wr (x) (hx : x ∈ O) : w.At x x := (ha _ hx).trans (br _).symm
    have hoP : IsOpen Pᶜ := (compact_covered B).isClosed.isOpen_compl
    have hrel : c.middle ⊆ Pᶜ := by
      intro x hx h
      obtain ⟨d,hd,hxd⟩ := mem_iUnion₂.mp h
      exact (Finset.mem_erase.mp hd).1 (Cell.unique_cell hx hxd (hmax d (hB.le hd)))
    have hbdry {x : E} (hx : x ∈ c.carrier) (hn : x ∉ c.middle) : x ∈ P := by
      obtain ⟨d,hd,hdim,hxd⟩ := hface c hc x hx hn
      exact mem_iUnion₂.mpr ⟨d,Finset.mem_erase.mpr ⟨fun eq => (eq ▸ hdim).false,hd⟩,hxd⟩
    have extw : Extends w c.carrier Pᶜ := by
      apply extends_of_chart c.chart
      rw [c.plate_chart]
      apply extend_plate (O := c.chart ⁻¹' O) (ho.preimage c.chart.continuous) (hoP.preimage c.chart.continuous)
      · rw [← c.plate_chart]; exact preimage_mono (hO _ hc)
      · rw [← c.middle_chart]; exact preimage_mono hrel
      · intro x hx; exact carry_at _ (wr _ hx)
      · intro x hx
        have hb : c.chart x ∈ c.carrier := show x ∈ c.chart ⁻¹' c.carrier by
          rw [c.plate_chart]; exact ⟨hx.1,sphere_subset_closedBall hx.2⟩
        have hn : c.chart x ∉ c.middle := fun h => by
          have h' : x ∈ plateOpen c.2 := c.middle_chart ▸ h
          exact (mem_ball_zero_iff.mp h'.2).ne (mem_sphere_zero_iff_norm.mp hx.2)
        have H := residual_fixed (ha _ (hO _ hc hb)) (br _) (ba _ (hbdry hb hn))
        simpa only [carry_refl] using carry_same c.chart.symm (y := x) H
    obtain ⟨v,D,hD,ds,vr,vf,va⟩ := extw
    refine ⟨v.trans b,D ∪ L,hD.union hL,subset_univ _,fun x => (vr x).trans (br x),?_,?_⟩
    · intro n x hx
      obtain ⟨h₁,h₂⟩ := not_or.mp hx
      simp [Change.trans,(vf n x h₁).1,(vf n x h₁).2,(bf n x h₂).1,(bf n x h₂).2]
    · intro x hx
      obtain ⟨d,hd,hxd⟩ := mem_iUnion₂.mp hx
      apply compose_match (ha _ (hO _ hd hxd)) (br _) (vr _)
      by_cases he : d = c
      · exact va _ (he ▸ hxd)
      · have hxP : x ∈ P := mem_iUnion₂.mpr ⟨d,Finset.mem_erase.mpr ⟨he,hd⟩,hxd⟩
        have hext : ∀ᶠ p in near x, p.2 ∉ D :=
          tendsto_snd.eventually (hD.isClosed.isOpen_compl.mem_nhds (fun hh => ds hh hxP))
        apply (show Same v refl x from ⟨hext.mono fun p hp => (vf _ _ hp).1,hext.mono fun p hp => (vf _ _ hp).2⟩).trans
        exact (residual_fixed (ha _ (hO _ hd hxd)) (br _) (ba _ hxP)).symm

/-- On any compact part of an open domain, a sequence of inverse chart germs
converging to the inclusion has globally defined representatives. -/
theorem compact_extension (a : Change E) {K O : Set E} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) (ha : ∀ x ∈ O, a.At x x) : Extends a K univ := by
  classical
  obtain ⟨δ,hδ,hsub⟩ := hK.exists_cthickening_subset_open hO hKO
  let e : E ≃ₜ E := Homeomorph.smulOfNeZero δ hδ.ne'
  let V := e ⁻¹' cthickening δ K
  have hV : IsCompact V := e.isCompact_preimage.mpr (hK.cthickening)
  let T := (Cell.finite_inside hV.isBounded).toFinset
  have memT (c : Cell) : c ∈ T ↔ c.carrier ⊆ V := Set.Finite.mem_toFinset _
  have cov : e ⁻¹' K ⊆ covered T := by
    intro x hx
    let c : Cell := (fun i => ⌊x i⌋,∅)
    have here : x ∈ c.carrier := fun i => ⟨Int.floor_le _,(Int.lt_floor_add_one _).le,by simp [c]⟩
    have mem : c ∈ T := (memT _).mpr (by
      intro y hy
      have dist₁ : ‖y-x‖ ≤ 1 := (pi_norm_le_iff_of_nonempty _).mpr fun i =>
        abs_le.mpr ⟨by change -1 ≤ y i - x i; linarith [(hy i).1,(here i).2.1],by change y i-x i ≤ 1; linarith [(hy i).2.1,(here i).1]⟩
      apply closedBall_subset_cthickening (show e x ∈ K from hx) δ
      change ‖δ • y - δ • x‖ ≤ δ
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
      simpa using mul_le_mul_of_nonneg_left dist₁ hδ.le)
    exact mem_iUnion₂.mpr ⟨c,mem,here⟩
  have hext := extend_cells (carry e.symm a) (hO.preimage e.continuous) (fun x hx => carry_at _ (ha _ hx))
    T (fun c hc => ((memT _).mp hc).trans (preimage_mono hsub)) (by
      intro c hc x hx hn
      obtain ⟨b,hd,hm,hs⟩ := Cell.on_face hx hn
      exact ⟨b,(memT _).mpr (hs.trans ((memT _).mp hc)),hd,hm⟩)
  obtain ⟨b,L,hL,-,br,bf,ba⟩ := hext
  exact extends_of_chart e ⟨b,L,hL,fun _ _ => trivial,br,bf,fun _ hx => ba _ (cov hx)⟩

end Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
