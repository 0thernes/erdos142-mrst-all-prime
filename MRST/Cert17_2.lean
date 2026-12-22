/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 2/12 for prime p = 17 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert17
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_2 : List (Nat × Nat × List Part) := [
  (3, 11, [(0, 3, 1), (3, 1, 2), (4, 7, 1), (11, 1, 2), (12, 4, 1)]),
  (7, 13, [(14, 2, 1), (13, 1, 2), (8, 5, 1), (7, 1, 2), (0, 7, 1)]),
  (6, 10, [(11, 5, 1), (10, 1, 2), (7, 3, 1), (6, 1, 2), (0, 6, 1)]),
  (6, 8, [(9, 7, 1), (8, 1, 2), (7, 1, 1), (6, 1, 2), (0, 6, 1)]),
  (0, 8, [(9, 7, 1), (8, 1, 2), (1, 7, 1), (0, 1, 2)])
]

theorem shard_2_ok : checkBatch 17 shard_2 = true := by decide +kernel

end MRST.Cert17
