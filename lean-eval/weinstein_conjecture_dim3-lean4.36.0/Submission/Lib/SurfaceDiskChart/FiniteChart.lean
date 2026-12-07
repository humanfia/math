import Mathlib

/-! # Finite punctures in a connected coordinate region -/

noncomputable section

namespace Submission.Lib.SurfaceDiskChart
namespace FiniteChart

open Set Metric Filter
open scoped Topology

theorem puncture_of_local {X : Type*} [TopologicalSpace X] [T1Space X]
    {U V : Set X} {p : X} (hU : IsPreconnected U) (hV : IsOpen V)
    (hp : p ∈ V) (hsub : V ⊆ U) (hc : IsPreconnected (V \ {p})) :
    IsPreconnected (U \ {p}) := by
  intro G H hG hH hcover hGm hHm
  have extend (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
      (hcov : U \ {p} ⊆ A ∪ B) (ha : ((U \ {p}) ∩ A).Nonempty)
      (hb : ((U \ {p}) ∩ B).Nonempty) (hv : V \ {p} ⊆ A) :
      ((U \ {p}) ∩ (A ∩ B)).Nonempty := by
    have hwhole : U ⊆ (A ∪ V) ∪ (B \ {p}) := by
      intro x hx
      by_cases he : x = p
      · exact Or.inl (Or.inr (he ▸ hp))
      · exact (hcov ⟨hx, he⟩).elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr ⟨h,he⟩)
    obtain ⟨x,hx,hxA,hxB⟩ := hU (A ∪ V) (B \ {p}) (hA.union hV) (hB.sdiff isClosed_singleton)
      hwhole (ha.imp fun _ h => ⟨h.1.1,Or.inl h.2⟩) (hb.imp fun _ h => ⟨h.1.1,h.2,h.1.2⟩)
    exact ⟨x,⟨hx,hxB.2⟩,hxA.elim id (fun hvx => hv ⟨hvx,hxB.2⟩),hxB.1⟩
  have hVS : V \ {p} ⊆ U \ {p} := sdiff_subset_sdiff_left hsub
  by_cases hg : ((V \ {p}) ∩ G).Nonempty
  · by_cases hh : ((V \ {p}) ∩ H).Nonempty
    · exact (hc G H hG hH (hVS.trans hcover) hg hh).imp fun _ h => ⟨hVS h.1,h.2⟩
    · exact extend G H hG hH hcover hGm hHm fun x hx =>
        (hcover (hVS hx)).resolve_right (fun h => hh ⟨x,hx,h⟩)
  · have h := extend H G hH hG (by simpa [union_comm] using hcover) hHm hGm fun x hx =>
      (hcover (hVS hx)).resolve_left (fun h => hg ⟨x,hx,h⟩)
    simpa only [inter_comm H G] using h

theorem punctured_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hd : 1 < Module.rank ℝ E) (x : E) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball x r \ {x}) := by
  let e := OpenPartialHomeomorph.univBall x r
  have hsrc (v : E) : v ∈ e.source := by simp [e]
  have htgt : e.target = ball x r := OpenPartialHomeomorph.univBall_target x hr
  have h0 : e 0 = x := OpenPartialHomeomorph.univBall_apply_zero x r
  have him : e '' ({0}ᶜ : Set E) = ball x r \ {x} := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨htgt ▸ e.map_source (hsrc u),fun h => hu (e.injOn (hsrc _) (hsrc _) (h.trans h0.symm))⟩
    · intro ⟨hv,hne⟩
      have hvt : v ∈ e.target := htgt.symm ▸ hv
      refine ⟨e.symm v,fun h => hne ?_, e.right_inv hvt⟩
      exact (e.right_inv hvt).symm.trans ((congrArg e h).trans h0)
  rw [← him]
  exact (isPathConnected_compl_singleton_of_one_lt_rank hd (0 : E)).isConnected.isPreconnected.image _
    (OpenPartialHomeomorph.continuous_univBall x r).continuousOn

theorem puncture_region {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [T1Space M] (hd : 1 < Module.rank ℝ E)
    {U : Set M} (hU : IsOpen U) (hc : IsPreconnected U) (p : M) :
    IsPreconnected (U \ {p}) := by
  by_cases hp : p ∈ U
  · let e := chartAt E p
    have he : p ∈ e.source := mem_chart_source E p
    have hN := (e.isOpen_image_source_inter hU).mem_nhds (show e p ∈ e '' (e.source ∩ U) from ⟨p,⟨he,hp⟩,rfl⟩)
    obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp hN
    have htarget : ball (e p) r ⊆ e.target := fun z hz => by
      obtain ⟨x,hx,rfl⟩ := hrsub hz
      exact e.map_source hx.1
    let V := e.symm '' ball (e p) r
    have hVo : IsOpen V := e.isOpen_image_symm_of_subset_target isOpen_ball htarget
    have hpV : p ∈ V := ⟨e p,mem_ball_self hr,e.left_inv he⟩
    have hVU : V ⊆ U := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨x,hx,rfl⟩ := hrsub hz
      simpa [e.left_inv hx.1] using hx.2
    apply puncture_of_local hc hVo hpV hVU
    have hVeq : V \ {p} = e.symm '' (ball (e p) r \ {e p}) := by
      ext x
      constructor
      · rintro ⟨⟨z,hz,rfl⟩,hne⟩
        exact ⟨z,⟨hz,fun h => hne ((congrArg e.symm h).trans (e.left_inv he))⟩,rfl⟩
      · rintro ⟨z,⟨hz,hne⟩,rfl⟩
        exact ⟨⟨z,hz,rfl⟩,fun h => hne ((e.right_inv (htarget hz)).symm.trans (congrArg e h))⟩
    rw [hVeq]
    exact (punctured_ball hd (e p) hr).image _ (e.symm.continuousOn.mono (sdiff_subset.trans htarget))
  · have h : U \ {p} = U := by ext x; simp only [Set.mem_sdiff, mem_singleton_iff, and_iff_left_iff_imp]; exact fun hx he => hp (he ▸ hx)
    simpa only [h] using hc

/-- Removing any finite set from a connected open region in a manifold of
dimension at least two preserves preconnectedness. -/
theorem finite_punctures {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [T1Space M] (hd : 1 < Module.rank ℝ E)
    {U : Set M} (hU : IsOpen U) (hc : IsPreconnected U) (P : Finset M) :
    IsPreconnected (U \ (P : Set M)) := by
  classical
  induction P using Finset.induction_on with
  | empty => simpa using hc
  | insert p P hp ih =>
    have h := puncture_region hd (hU.sdiff P.finite_toSet.isClosed) ih p
    simpa [sdiff_sdiff, union_comm] using h

section Moving

open scoped Manifold ContDiff
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A diffeomorphism fixed outside an open set can move the given point. -/
def CanMove (W : Set M) (x y : M) : Prop :=
  ∃ d : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M, d x = y ∧ ∀ z ∉ W, d z = z

theorem CanMove.refl (W : Set M) (x : M) : CanMove (E := E) W x x :=
  ⟨Diffeomorph.refl _ _ _,rfl,fun _ _ => rfl⟩

theorem CanMove.trans {W : Set M} {x y z : M} (h : CanMove (E := E) W x y) (k : CanMove (E := E) W y z) :
    CanMove (E := E) W x z := by
  obtain ⟨d,hd,hfi⟩ := h
  obtain ⟨g,hg,hgi⟩ := k
  exact ⟨d.trans g,by simp [hd,hg],fun a ha => by simp [hfi a ha,hgi a ha]⟩

theorem CanMove.symm {W : Set M} {x y : M} (h : CanMove (E := E) W x y) : CanMove (E := E) W y x := by
  obtain ⟨d,rfl,hfi⟩ := h
  exact ⟨d.symm,d.symm_apply_apply _,fun a ha => by
    calc
      d.symm a = d.symm (d a) := congrArg d.symm (hfi a ha).symm
      _ = a := d.symm_apply_apply _⟩

/-- A locally transitive family of diffeomorphisms supported in a connected
open set acts transitively on the whole set. -/
theorem move_in_connected {W : Set M} (hW : IsOpen W) (hconn : IsPreconnected W)
    (hlocal : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, CanMove (E := E) W x y) {x y : M} (hx : x ∈ W) (hy : y ∈ W) :
    CanMove (E := E) W x y := by
  let A := {a ∈ W | CanMove (E := E) W x a}
  let B := {a ∈ W | ¬CanMove (E := E) W x a}
  have ha : IsOpen A := isOpen_iff_mem_nhds.mpr fun a ha => by
    filter_upwards [hW.mem_nhds ha.1,hlocal a ha.1] with b hb hm
    exact ⟨hb,ha.2.trans hm⟩
  have hb : IsOpen B := isOpen_iff_mem_nhds.mpr fun a ha => by
    filter_upwards [hW.mem_nhds ha.1,hlocal a ha.1] with b hb hm
    exact ⟨hb,fun h => ha.2 (h.trans hm.symm)⟩
  have hdis : Disjoint A B := Set.disjoint_left.mpr fun a h₁ h₂ => h₂.2 h₁.2
  have hcov : W ⊆ A ∪ B := fun a h => (em (CanMove (E := E) W x a)).elim
    (fun e => Or.inl ⟨h,e⟩) (fun e => Or.inr ⟨h,e⟩)
  rcases hconn.subset_or_subset ha hb hdis hcov with h | h
  · exact (h hy).2
  · exact False.elim ((h hx).2 (CanMove.refl W x))

/-- Finitely many points in a connected open set of dimension at least two
can be moved into a chosen infinite subset once small supported motions exist. -/
theorem gather_finite [T1Space M] (hd : 1 < Module.rank ℝ E) {W G : Set M} (hW : IsOpen W)
    (hc : IsPreconnected W) (hGW : G ⊆ W) (hG : G.Infinite) (P : Finset M) (hP : (P : Set M) ⊆ W)
    (hlocal : ∀ V : Set M, IsOpen V → ∀ x ∈ V, ∀ᶠ y in 𝓝 x, CanMove (E := E) V x y) :
    ∃ d : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M, (∀ p ∈ P, d p ∈ G) ∧ ∀ z ∉ W, d z = z := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl _ _ _,by simp,fun _ _ => rfl⟩
  | @insert p P hp ih =>
    obtain ⟨d,hg,hfix⟩ := ih (fun x hx => hP (Finset.mem_insert_of_mem hx))
    let F := P.image d
    have hpF : d p ∉ F := by
      rintro h
      obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
      exact hp (d.injective he ▸ hq)
    have hdp : d p ∈ W := by
      by_contra hh
      have he := d.injective (hfix (d p) hh)
      exact hh (he.symm ▸ hP (Finset.mem_insert_self p P))
    obtain ⟨y,hy,hyF⟩ := hG.exists_notMem_finset F
    let V := W \ (F : Set M)
    have hV : IsOpen V := hW.sdiff F.finite_toSet.isClosed
    obtain ⟨g,hgy,hgfix⟩ := move_in_connected hV (finite_punctures hd hW hc F) (hlocal V hV)
      (show d p ∈ V from ⟨hdp,hpF⟩) (show y ∈ V from ⟨hGW hy,hyF⟩)
    refine ⟨d.trans g,?_,?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simpa [Diffeomorph.coe_trans,hgy] using hy
      · have hF : d q ∈ F := Finset.mem_image.mpr ⟨q,hq,rfl⟩
        simpa [Diffeomorph.coe_trans,hgfix (d q) (fun h => h.2 hF)] using hg q hq
    · intro q hq
      simp [Diffeomorph.coe_trans,hfix q hq,hgfix q (fun h => hq h.1)]

end Moving

end FiniteChart
end Submission.Lib.SurfaceDiskChart
