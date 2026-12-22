/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 1/12 for prime p = 17 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert17
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_1 : List (Nat × Nat × List Part) := [
  (2, 11, [(0, 2, 1), (2, 1, 2), (3, 8, 1), (11, 1, 2), (12, 4, 1)]),
  (6, 13, [(14, 2, 1), (13, 1, 2), (7, 6, 1), (6, 1, 2), (0, 6, 1)]),
  (7, 14, [(15, 1, 1), (14, 1, 2), (8, 6, 1), (7, 1, 2), (0, 7, 1)]),
  (1, 9, [(10, 6, 1), (9, 1, 2), (2, 7, 1), (1, 1, 2), (0, 1, 1)])
]

theorem shard_1_ok : checkBatch 17 shard_1 = true := by decide +kernel

end MRST.Cert17
