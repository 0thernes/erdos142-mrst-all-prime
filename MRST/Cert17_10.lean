/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 10/12 for prime p = 17 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert17
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_10 : List (Nat × Nat × List Part) := [
  (2, 9, [(0, 2, 1), (2, 1, 2), (3, 6, 1), (9, 1, 2), (10, 6, 1)]),
  (8, 13, [(14, 2, 1), (13, 1, 2), (9, 4, 1), (8, 1, 2), (0, 8, 1)]),
  (8, 11, [(12, 4, 1), (11, 1, 2), (9, 2, 1), (8, 1, 2), (0, 8, 1)]),
  (6, 11, [(12, 4, 1), (11, 1, 2), (7, 4, 1), (6, 1, 2), (0, 6, 1)]),
  (6, 7, [(8, 8, 1), (7, 1, 2), (6, 1, 2), (0, 6, 1)])
]

theorem shard_10_ok : checkBatch 17 shard_10 = true := by decide +kernel

end MRST.Cert17
