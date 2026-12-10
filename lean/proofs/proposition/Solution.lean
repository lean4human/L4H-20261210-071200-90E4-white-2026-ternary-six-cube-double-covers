-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.TernaryDoubleCover.LowerBoundSix

private def toUpstreamBox (box : WhiteSixBox) : BoxCover.Box 6 :=
  ⟨box.side, box.side_nonempty, box.side_proper⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro boxes h
  have hcover (x : BoxCover.Point 6) :
      (boxes.map toUpstreamBox).countP (fun b => x ∈ b.pts) = 2 := by
    rw [Multiset.countP_map]
    simpa only [Function.comp_apply, BoxCover.Box.pts, WhiteSixBox.pts,
      toUpstreamBox] using h x
  simpa only [Multiset.card_map] using
    BoxCover.multiset_f6_ge_64 (boxes.map toUpstreamBox) hcover
