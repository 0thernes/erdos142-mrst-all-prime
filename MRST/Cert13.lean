/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST threshold exclusion for prime p = 13 (zero native_decide). -/
module

public import MRST.Cert13_0
public import MRST.Cert13_1
public import MRST.Cert13_2
public import MRST.Cert13_3

@[expose] public section

namespace MRST
open MRST.MiddleKernel MRST.Cert13

private def allShards_13 : List (List (Nat × Nat × List Part)) :=
  [shard_0, shard_1, shard_2, shard_3]

private theorem covers_13 : coversAll 13 allShards_13.flatten = true := by decide +kernel

theorem mrst_p13_upper : ∀ H : Nat → Bool, IsAPTransversal 13 (13 * (13 - 1) + 3) H → 13 + 2 ≤ countIcc (13 * (13 - 1) + 3) H := by
  apply upper_from_batches_all (by decide) (by decide) allShards_13 covers_13
  intro b hb
  simp only [allShards_13, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact shard_0_ok
  · exact shard_1_ok
  · exact shard_2_ok
  · exact shard_3_ok

end MRST
