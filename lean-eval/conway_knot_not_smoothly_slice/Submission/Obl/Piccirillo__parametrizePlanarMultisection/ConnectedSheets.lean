import Submission.Obl.Piccirillo__parametrizePlanarMultisection.CoverAtlas

namespace Submission.Obl.Piccirillo__parametrizePlanarMultisection

open Set Function Filter Metric
open scoped Topology

/-- Preconnectedness passes to a dense subset if the omitted points each
have a relative neighborhood in the subset which is preconnected. -/
theorem preconnected_of_punctured_germs {X : Type*} [TopologicalSpace X] {S R : Set X}
    (conn : IsPreconnected S) (dense : closure R = S)
    (germs : ∀ x ∈ S, x ∉ R → ∃ K ∈ 𝓝[R] x, K ⊆ R ∧ IsPreconnected K) : IsPreconnected R := by
  have sub : R ⊆ S := dense ▸ subset_closure
  intro U V ou ov cover hitU hitV
  have cl : S ⊆ closure (R ∩ U) ∪ closure (R ∩ V) := by
    rw [← dense,← closure_union]
    apply closure_mono
    exact fun x hx => (cover hx).elim (fun h => Or.inl ⟨hx,h⟩) (fun h => Or.inr ⟨hx,h⟩)
  obtain ⟨x,xS,xU,xV⟩ := isPreconnected_closed_iff.mp conn _ _ isClosed_closure isClosed_closure cl
    (hitU.imp fun _ h => ⟨sub h.1,subset_closure h⟩) (hitV.imp fun _ h => ⟨sub h.1,subset_closure h⟩)
  by_cases xR : x ∈ R
  · rcases cover xR with hu | hv
    · obtain ⟨y,yu,yr,yv⟩ := mem_closure_iff.mp xV U ou hu
      exact ⟨y,yr,yu,yv⟩
    · obtain ⟨y,yv,yr,yu⟩ := mem_closure_iff.mp xU V ov hv
      exact ⟨y,yr,yu,yv⟩
  · obtain ⟨K,kn,ks,kc⟩ := germs x xS xR
    obtain ⟨W,ow,xw,ws⟩ := mem_nhdsWithin.mp kn
    obtain ⟨y,yw,yr,yu⟩ := mem_closure_iff.mp xU W ow xw
    obtain ⟨z,zw,zr,zv⟩ := mem_closure_iff.mp xV W ow xw
    exact (kc U V ou ov (ks.trans cover) ⟨y,ws ⟨yw,yr⟩,yu⟩ ⟨z,ws ⟨zw,zr⟩,zv⟩).imp
      (fun _ h => ⟨ks h.1,h.2⟩)

theorem SheetGerm.punctured_neighborhood {S : Set (ℂ × ℂ)} {x : ℂ × ℂ} {V : Finset ℂ} {m : ℕ}
    (g : SheetGerm S x m) (hx : x.1 ∈ V) :
    ∃ K ∈ 𝓝[regularPart S V] x, K ⊆ regularPart S V ∧ IsPreconnected K := by
  obtain ⟨r,hr,small⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (g.regular_near V))
  let B := ball (0 : ℂ) r \ {0}
  let K := g.param '' B
  have hK : K ⊆ regularPart S V := by rintro _ ⟨u,hu,rfl⟩; exact small hu.1 hu.2
  refine ⟨K,?_,hK,(preconnected_punctured_ball (by rw [Complex.rank_real_complex]; norm_num) 0 hr).image
    g.param g.smooth.continuous.continuousOn⟩
  have co : g.coord x = 0 := (congrArg g.coord g.center).symm.trans (g.left_inv 0)
  have ballNear : ∀ᶠ y in 𝓝 x, g.coord y ∈ ball 0 r :=
    (g.smoothCoord.continuous.tendsto x) (U := ball 0 r) (by rw [co]; exact ball_mem_nhds _ hr)
  rw [mem_nhdsWithin_iff_eventually]
  filter_upwards [ballNear, eventually_nhdsWithin_iff.mp g.onto] with y hy eq hr
  have back := eq hr.1
  refine ⟨g.coord y,⟨hy,?_⟩,back⟩
  intro h
  have same : x = y := g.center.symm.trans ((congrArg g.param h).symm.trans back)
  exact hr.2 (same ▸ hx)

theorem CoverAtlas.regular_preconnected {n : ℕ} {S : Set (ℂ × ℂ)} {V : Finset ℂ}
    (A : CoverAtlas n S V) (conn : IsPreconnected S) : IsPreconnected (regularPart S V) := by
  apply preconnected_of_punctured_germs conn (closure_regularPart A.closed A.square)
  intro x hx hr
  have hv : x.1 ∈ V := not_not.mp fun h => hr ⟨hx,h⟩
  exact (square_sheet_germ hx (A.square _ hv)).elim (fun h => h.some.punctured_neighborhood hv)
    (fun h => h.some.punctured_neighborhood hv)

/-- Local path connectedness lifts through a local homeomorphism. -/
theorem local_path_connected_of_chart {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {p : E → X} (hp : IsLocalHomeomorph p) : LocallyPathConnectedSpace E where
  path_connected_basis x := hasBasis_self.mpr fun U hU => by
    obtain ⟨e,he,_⟩ := hp x
    have both : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) :=
      inter_mem (e.open_target.mem_nhds (e.map_source he))
        ((e.continuousAt_symm (e.map_source he)) (by simpa only [e.left_inv he] using hU))
    obtain ⟨D,⟨dn,dc⟩,ds⟩ := (path_connected_basis (e x)).mem_iff.mp both
    refine ⟨e.symm '' D, ?_, dc.image' (e.continuousOn_symm.mono (fun y hy => (ds hy).1)), ?_⟩
    · simpa only [e.left_inv he] using e.symm.image_mem_nhds (e.map_source he) dn
    · rintro _ ⟨y,hy,rfl⟩
      exact (ds hy).2

theorem CoverAtlas.regular_pathConnected {n : ℕ} {S : Set (ℂ × ℂ)} {V : Finset ℂ}
    (A : CoverAtlas n S V) (conn : IsConnected S) : PathConnectedSpace (regularPart S V) := by
  let _ := regularBase_locallyPathConnected V
  let _ := local_path_connected_of_chart A.covering.isLocalHomeomorph
  have non : (regularPart S V).Nonempty := by
    rw [← closure_nonempty_iff,closure_regularPart A.closed A.square]
    exact conn.nonempty
  let _ : ConnectedSpace (regularPart S V) := isConnected_iff_connectedSpace.mp
    ⟨non,A.regular_preconnected conn.isPreconnected⟩
  exact .of_locallyPathConnectedSpace

/-- On a connected simple multisection every two sheets of a regular
fiber are related by the monodromy of a single based loop. -/
theorem CoverAtlas.monodromy_transitive {n : ℕ} {S : Set (ℂ × ℂ)} {V : Finset ℂ}
    (A : CoverAtlas n S V) (conn : IsConnected S) (b : regularBase V) (u v : A.proj ⁻¹' {b}) :
    ∃ γ : Path b b, A.covering.monodromy (.mk γ) u = v := by
  let _ := A.regular_pathConnected conn
  let lift := PathConnectedSpace.somePath u.val v.val
  let loop := (lift.map A.covering.continuous).cast u.property.symm v.property.symm
  exact ⟨loop,Subtype.ext ((A.covering.monodromy_eq_apply_one (γ := loop)
    (Γ := lift.toContinuousMap) (e := u) rfl lift.source).trans lift.target)⟩

end Submission.Obl.Piccirillo__parametrizePlanarMultisection
