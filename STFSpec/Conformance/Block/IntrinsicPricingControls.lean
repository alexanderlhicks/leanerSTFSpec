/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block
import STFSpec.Fork.Amsterdam

/-!
# Intrinsic transaction pricing controls

Library `EthConformance`. Check both costs through the Block facade.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §4 (Q111).
-/

namespace STFSpec.Conformance

open STFSpec.Base STFSpec.Block STFSpec.Vm.Core

private def emptyTable : PrecompileTable Id where
  lookup _ := none
  addresses := ∅
  lookup_iff _ := by simp only [Option.isSome_none, Bool.false_eq_true, Std.ExtTreeSet.not_mem_empty]
  meter_law _ _ _ _ h := by contradiction

private def amsterdam : BlockConfig Id where
  gas := STFSpec.Fork.Amsterdam.gasCosts
  stateGas := STFSpec.Fork.Amsterdam.stateGasCosts
  block := STFSpec.Fork.Amsterdam.blockParams
  tx := STFSpec.Fork.Amsterdam.txParams
  system := STFSpec.Fork.Amsterdam.systemAddrs
  depositEventSignatureHash := Hash32.ofBytes32 (FixedBytes.ofNat 3)
  precompiles := emptyTable
  limits := STFSpec.Fork.Amsterdam.vmLimits
  requestTags := ⟨11, 22, 33, 44, 55⟩

private def repriced : BlockConfig Id :=
  { amsterdam with
    gas := { amsterdam.gas with
      txBase := 19
      coldAccountAccess := 17
      txValueCost := 23
      createAccess := 29
      codeInitPerWord := 7
      txDataTokenStandard := 3
      txDataTokenFloor := 11
      txAccessListAddress := 5
      txAccessListStorageKey := 7
      executionPerAuthBaseCost := 31 }
    tx := { amsterdam.tx with
      accessListAddressFloorTokens := 13
      accessListStorageKeyFloorTokens := 17 } }

private def sender : Address := Address.ofNat 0
private def other : Address := Address.ofNat 31
private def mixed : Bytes := Bytes.ofList [0, 255, 0]
private def initCode : Bytes := Bytes.generate 33 (fun i => if i = 32 then 255 else 0)
private def storageKey : Bytes32 := FixedBytes.ofNat (2^248 + 13)
private def accesses : Array Access :=
  #[⟨other, #[storageKey, storageKey]⟩, ⟨other, #[]⟩, ⟨other, #[storageKey]⟩]
private def auth : Authorization :=
  ⟨U256.zero, other, U64.one, U8.ofNat 2, U256.ofNat 3, U256.ofNat 4⟩

private def legacy (to : Option Address) (value : U256) (data : Bytes) : Transaction :=
  .legacy ⟨U256.ofNat 7, 17, 0, to, value, data, U256.ofNat 27, U256.zero, U256.zero⟩

private def accessTx (to : Option Address) (data : Bytes) : Transaction :=
  .accessList ⟨U64.one, U256.ofNat 7, 17, 0, to, U256.one, data, accesses,
    U256.one, U256.zero, U256.zero⟩

private def feeMarket (to : Option Address) (data : Bytes) : Transaction :=
  .feeMarket ⟨U64.one, U256.ofNat 7, 9, 0, 0, to, U256.one, data, accesses,
    U256.one, U256.zero, U256.zero⟩

private def blob : Transaction :=
  .blob ⟨U64.one, U256.ofNat 7, 9, 0, 0, sender, U256.one, mixed, accesses,
    U256.zero, #[], U256.one, U256.zero, U256.zero⟩

private def setCode (authorizations : Array Authorization) : Transaction :=
  .setCode ⟨U64.one, U64.ofNat 7, 9, 0, 0, sender, U256.one, mixed, accesses,
    authorizations, U256.one, U256.zero, U256.zero⟩

private def result (cfg : BlockConfig Id) (tx : Transaction) : Nat × Nat :=
  let cost := calculateIntrinsicCost cfg tx sender
  (cost.execution, cost.calldataFloor)

#guard result amsterdam (legacy (some sender) U256.one mixed) == (12024, 12192)
#guard result repriced (legacy (some sender) U256.one Bytes.empty) == (19, 19)
#guard result repriced (legacy (some sender) U256.one mixed) == (37, 118)
#guard result repriced (legacy (some other) U256.zero mixed) == (54, 135)
#guard result repriced (legacy (some other) (U256.ofNat (2^256 - 1)) mixed) == (77, 158)
#guard result repriced (legacy none U256.one initCode) == (170, 1137)
#guard result repriced (accessTx (some sender) mixed) == (1063, 1108)
#guard result repriced (feeMarket (some sender) mixed) == (1063, 1108)
#guard result repriced (accessTx none initCode) == (1196, 2127)
#guard result repriced (feeMarket none initCode) == (1196, 2127)
#guard result repriced blob == (1063, 1108)
#guard result repriced (setCode #[]) == (1063, 1108)
#guard result repriced (setCode #[auth]) == (1094, 1108)
#guard result repriced (setCode #[auth, auth]) == (1125, 1108)
#guard result { repriced with gas := { repriced.gas with zero := 2^260 } }
    (setCode #[auth, auth]) == (1125, 1108)
#guard result { repriced with gas := { repriced.gas with txDataTokenStandard := 0 } }
    (accessTx (some sender) mixed) == (1045, 1009)
#guard result { repriced with gas := { repriced.gas with txDataTokenFloor := 0 } }
    (accessTx (some sender) mixed) == (73, 19)
#guard result { repriced with gas := { repriced.gas with txDataTokenFloor := 0 } }
    (legacy (some sender) U256.one mixed) == (37, 19)
#guard result { repriced with gas := { repriced.gas with executionPerAuthBaseCost := 2^260 } }
    (setCode #[auth, auth]) == (1063 + 2^261, 1108)
#guard result { repriced with gas := { repriced.gas with txDataTokenFloor := 2^260 } }
    (accessTx (some sender) mixed) == (73 + 90 * 2^260, 19 + 99 * 2^260)

end STFSpec.Conformance
