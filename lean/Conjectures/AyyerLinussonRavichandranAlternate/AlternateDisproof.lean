import Conjectures.AyyerLinussonRavichandranAlternate.AlternateWitness
import Conjectures.AyyerLinussonRavichandranAlternate.AltCertificate.SameRaw
import Conjectures.AyyerLinussonRavichandranAlternate.AltCertificate.CrossRaw

namespace ArborealBunkbed

/-- Disproof of ALR v1, Conjecture 2.7 with the prescribed ten posts. -/
theorem alternate_false : ¬ AltStatement.Conjecture := by
  apply AlternateWitness.false_of_wired
  rw [AlternateWitness.wired_eq_raw, AlternateWitness.wired_eq_raw,
      AltCertificate.Cross.Raw.wired_raw, AltCertificate.Same.Raw.wired_raw]
  decide

end ArborealBunkbed
