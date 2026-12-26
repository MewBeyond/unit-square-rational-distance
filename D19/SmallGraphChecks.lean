import D19.SmallGraphs

namespace D19.Higher
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem cubic_four : four.length=6 ∧ four.all (fun e => fourCheck e.1) = true := by
  decide +kernel

theorem quartic_case_a : quarticCheck (quarticReps[0].1) = true := by decide +kernel
theorem quartic_case_b : quarticCheck (quarticReps[1].1) = true := by decide +kernel
theorem quartic_case_c : quarticCheck (quarticReps[2].1) = true := by decide +kernel
theorem quartic_case_d : quarticCheck (quarticReps[3].1) = true := by decide +kernel

theorem quartic_checks :
    quarticReps.length=4 ∧ quarticReps.all (fun e => quarticCheck e.1) = true := by
  refine ⟨rfl,?_⟩
  change (quarticCheck (quarticReps[0].1) && (quarticCheck (quarticReps[1].1) &&
    (quarticCheck (quarticReps[2].1) && (quarticCheck (quarticReps[3].1) && true))))=true
  rw [quartic_case_a,quartic_case_b,quartic_case_c,quartic_case_d]
  rfl

end D19.Higher
