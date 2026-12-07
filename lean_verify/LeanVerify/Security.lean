import LeanVerify.Invariants
namespace LeanVerify
theorem trinidad_tobago_sovereign_ai_paused_fail_closed (st : NodeGuardState) (n c : Nat) (sig : Bool)
    (hP : st.paused = true) : trinidad_tobago_sovereign_aiExecute st n c sig = none := by
  simp [trinidad_tobago_sovereign_aiExecute, hP]

theorem trinidad_tobago_sovereign_ai_bad_sig_fail_closed (st : NodeGuardState) (n c : Nat) :
    trinidad_tobago_sovereign_aiExecute st n c false = none := by
  simp [trinidad_tobago_sovereign_aiExecute]

theorem trinidad_tobago_sovereign_ai_replay_rejected (st : NodeGuardState) (n c : Nat) (sig : Bool)
    (hSeen : st.usedNonces.contains n = true) : trinidad_tobago_sovereign_aiExecute st n c sig = none := by
  unfold trinidad_tobago_sovereign_aiExecute
  rw [hSeen]
  simp
end LeanVerify
