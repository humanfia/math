import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.EdgeWindow

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set

namespace EdgeWindow

variable {V : Type*} {W : EdgeWindow V} {P : FlatLanes V}

structure Fits (W : EdgeWindow V) (P : FlatLanes V) : Prop where
  left : W.base.next.symm W.a=P.left
  mid : W.a=P.mid
  right : W.b=P.right
  band : ∀ i, i∈Icc W.lo W.hi → (i:ℤ)∈P.band

namespace Fits

variable [DecidableEq V] [Fintype V] [Nonempty V] (fit : W.Fits P) (sep : P.Separated)

include fit sep in
private theorem decrease (p q : W.Placement) (dec : p.decrease q) : P.Moves p.cycle q.cycle := by
  rcases dec with ⟨gone,same⟩|⟨gone,same⟩
  · apply P.lower (D := p.cycle) (E := q.cycle) sep W.a rfl _ ((p.first).trans (gone.symm.trans (congrArg (·+1) q.first.symm)))
      (.inl ⟨fit.left,fit.mid⟩) (by change (p.number W.a:ℤ)∈P.band; rw [p.first]; exact fit.band _ p.hu) (by change (q.number W.a:ℤ)∈P.band; rw [q.first]; exact fit.band _ q.hu)
    intro x hx
    change q.number x=p.number x
    simp only [Placement.number,ite_eq_right hx,same]
  · apply P.lower (D := p.cycle) (E := q.cycle) sep W.b rfl _ ((p.second).trans (gone.symm.trans (congrArg (·+1) q.second.symm)))
      (.inr ⟨(W.base.next.symm_apply_apply W.a).trans fit.mid,fit.right⟩)
      (by change (p.number W.b:ℤ)∈P.band; rw [p.second]; exact fit.band _ p.hv) (by change (q.number W.b:ℤ)∈P.band; rw [q.second]; exact fit.band _ q.hv)
    intro x hx
    change q.number x=p.number x
    simp only [Placement.number,ite_eq_right hx,same]

include fit sep in
private theorem compress (p z : W.Placement) (u : z.u≤p.u) (v : z.v≤p.v)
    (orient : p.u<p.v ↔ z.u<z.v) : P.Moves p.cycle z.cycle := by
  generalize eq : p.u+p.v=m
  induction m using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    by_cases equal : p=z
    · subst p
      exact P.moves_refl sep z.cycle
    obtain ⟨q,step,hu,hv,order,smaller⟩ := W.smaller p z equal u v orient
    exact (fit.decrease sep p q step).trans (ih _ (smaller.trans_eq eq) q hu hv order rfl)

include fit sep in
private theorem flip : P.Moves W.plus.cycle W.minus.cycle := by
  let F := W.plus
  let K := W.minus
  have fixed (x : V) (xa : x≠W.a) (xb : x≠W.b) : K.cycle.level x=F.cycle.level x :=
    (K.other x xa xb).trans (F.other x xa xb).symm
  have fv : F.cycle.level W.a=W.lo := F.first
  have fw : F.cycle.level W.b=W.lo+1 := F.second
  have kv : K.cycle.level W.a=W.lo+1 := K.first
  have kw : K.cycle.level W.b=W.lo := K.second
  have lower : (W.lo:ℤ)∈P.band := fit.band W.lo ⟨le_rfl,W.wide.le⟩
  have upper : ((W.lo+1:ℕ):ℤ)∈P.band := fit.band (W.lo+1) ⟨Nat.le_succ _,W.wide⟩
  have prev := W.outside _ (UnitFlip.left_ne (D := W.base) (a := W.a)) UnitFlip.left_ne_right
  rcases prev with below|above
  · have prevLevel : F.cycle.level (F.cycle.next.symm W.a)=W.base.level (W.base.next.symm W.a) :=
      F.other _ UnitFlip.left_ne UnitFlip.left_ne_right
    have swap : UnitFlip F.cycle K.cycle W.a := ⟨rfl,kv.trans fw.symm,kw.trans fv.symm,fixed,
      .inl ⟨prevLevel.trans_lt (below.trans_eq fv.symm),fw.trans (congrArg (·+1) fv.symm)⟩⟩
    exact P.unit_flip sep swap fit.left fit.mid fit.right (fv ▸ lower) (fw ▸ upper)
  · have prevLevel : K.cycle.level (K.cycle.next.symm W.a)=W.base.level (W.base.next.symm W.a) :=
      K.other _ UnitFlip.left_ne UnitFlip.left_ne_right
    have compare : K.cycle.level W.a<K.cycle.level (K.cycle.next.symm W.a) := by rw [kv,prevLevel]; exact (Nat.succ_le_of_lt W.wide).trans_lt above
    have swap : UnitFlip K.cycle F.cycle W.a := ⟨rfl,fv.trans kw.symm,fw.trans kv.symm,
      fun x xa xb => (fixed x xa xb).symm,.inr ⟨compare,kv.trans (congrArg (·+1) kw.symm)⟩⟩
    exact (P.unit_flip sep swap fit.left fit.mid fit.right (kv ▸ upper) (kw ▸ lower)).symm

include fit sep in
private theorem to_plus (p : W.Placement) : P.Moves p.cycle W.plus.cycle := by
  obtain ⟨u,_⟩ := p.hu
  obtain ⟨v,_⟩ := p.hv
  rcases lt_or_gt_of_ne p.ne with inc|dec
  · exact fit.compress sep p W.plus u (by change W.lo+1≤p.v; omega) (by change p.u<p.v ↔ W.lo<W.lo+1; omega)
  · apply (fit.compress sep p W.minus (by change W.lo+1≤p.u; omega) v
      (by change p.u<p.v ↔ W.lo+1<W.lo; omega)).trans
    exact (fit.flip sep).symm

/-- Every assignment of the two endpoint indices to the repeated cutting
plane gives the same grid-move class, including opposite orders. -/
theorem moves (fit : W.Fits P) (sep : P.Separated) (p q : W.Placement) : P.Moves p.cycle q.cycle :=
  (fit.to_plus sep p).trans (fit.to_plus sep q).symm

end Fits
end EdgeWindow

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
