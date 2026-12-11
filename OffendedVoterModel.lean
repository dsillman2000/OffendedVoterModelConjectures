import OffendedVoterModel.Proof.Conjectures
import OffendedVoterModel.Proof.EpochConjecturesFinal

/-!
# Conjectures 4.1 and 4.2 of *The offended voter model*

Formalization of a conditional proof of Conjectures 4.1 and 4.2 (with the corrected
odd-mode series) of

  R. Eichhorn, F. Hermann, M. Seiler, *The offended voter model*,
  Electron. J. Probab. 31 (2026), article no. 4, arXiv:2502.18619,

from a single external input, Tropp's matrix Freedman inequality, recorded as the
`Prop`-valued hypothesis `External.DiscreteMatrixFreedmanStatement`.

Both conjectures remain **open** unconditionally: the input is a hypothesis of the
theorems below, not an axiom of this development. Neither conjecture is asserted as
proved. Only the literally printed form of Conjecture 4.2, with the exponent
`(j+1)^2` and the series `b`, is refuted; see `literal_conj_4_2_false`.

Entry points:

* `OffendedVoterModel.Proof.noDenseDisconnection_of_freedman` — the probabilistic core,
  no dense disconnection at any fixed density, from the Freedman hypothesis.
* `OffendedVoterModel.Proof.conj_4_1_and_4_2_of_freedman` — the two conjectures in
  their corrected form, from the same hypothesis.

See `README.md` for the correspondence between the paper and this development.
-/
