/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 9/12 for prime p = 17 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert17
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_9 : List (Nat × Nat × List Part) := [
  (2, 8, [(0, 2, 1), (2, 1, 2), (3, 5, 1), (8, 1, 2), (9, 7, 1)]),
  (4, 8, [(0, 4, 1), (4, 1, 2), (5, 3, 1), (8, 1, 2), (9, 7, 1)]),
  (5, 8, [(9, 7, 1), (8, 1, 2), (6, 2, 1), (5, 1, 2), (0, 5, 1)]),
  (5, 11, [(12, 4, 1), (11, 1, 2), (6, 5, 1), (5, 1, 2), (0, 5, 1)]),
  (7, 8, [(9, 7, 1), (8, 1, 2), (7, 1, 2), (0, 7, 1)])
]

theorem shard_9_ok : checkBatch 17 shard_9 = true := by decide +kernel

end MRST.Cert17
