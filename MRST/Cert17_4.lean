/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 4/12 for prime p = 17 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert17
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_4 : List (Nat × Nat × List Part) := [
  (4, 13, [(14, 2, 1), (13, 1, 2), (5, 8, 1), (4, 1, 2), (0, 4, 1)]),
  (4, 10, [(0, 4, 1), (4, 1, 2), (5, 5, 1), (10, 1, 2), (11, 5, 1)]),
  (8, 14, [(15, 1, 1), (14, 1, 2), (9, 5, 1), (8, 1, 2), (0, 8, 1)]),
  (1, 10, [(11, 5, 1), (10, 1, 2), (2, 8, 1), (1, 1, 2), (0, 1, 1)]),
  (7, 7, [(8, 8, 1), (7, 1, 3), (0, 7, 1)]),
  (8, 16, [(0, 8, 1), (8, 1, 2), (9, 7, 1), (16, 1, 1)])
]

theorem shard_4_ok : checkBatch 17 shard_4 = true := by decide +kernel

end MRST.Cert17
