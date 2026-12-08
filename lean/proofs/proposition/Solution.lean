-- trureturing-ref: 6c7958c1a9364a81a5d84f1ec67bd3484a2915ea
import Target
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOrnaments

open D5.S3.Combinatorics.EdgeLabeling

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ G g hG hg
  obtain ⟨attains, lower⟩ := DDMOGFourNodeOrnaments.twoCycles_fourNode_minimum hG hg
  refine ⟨?_, fun L hL => (lower L hL).1⟩
  intro hn
  exact ⟨⟨by decide, attains hn⟩, fun L hL => (lower L hL).2⟩
