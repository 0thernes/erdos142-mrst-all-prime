/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 7/12 for prime p = 17 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert17
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_7 : List (Nat × Nat × List Part) := [
  (4, 11, [(12, 4, 1), (11, 1, 2), (5, 6, 1), (4, 1, 2), (0, 4, 1)]),
  (3, 9, [(0, 3, 1), (3, 1, 2), (4, 5, 1), (9, 1, 2), (10, 6, 1)]),
  (5, 14, [(15, 1, 1), (14, 1, 2), (6, 8, 1), (5, 1, 2), (0, 5, 1)]),
  (5, 7, [(8, 8, 1), (7, 1, 2), (6, 1, 1), (5, 1, 2), (0, 5, 1)]),
  (8, 15, [(0, 8, 1), (8, 1, 2), (9, 6, 1), (15, 1, 2)]),
  (7, 16, [(0, 7, 1), (7, 1, 2), (8, 8, 1), (16, 1, 1)])
]

theorem shard_7_ok : checkBatch 17 shard_7 = true := by decide +kernel

end MRST.Cert17
