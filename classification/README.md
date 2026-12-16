# VIRAMELIS I: full Lean formalization

Viktor Diakin ([ORCID](https://orcid.org/0009-0005-9821-6604)) ·
[Hexagon preprint](https://hexagonmath.org/2611.00604v1) · CC BY 4.0

This development verifies the 22/21 optimal tables, the equality cases at
8/27, the original table's sharp second minimum, and the transfer to
double-occurrence event logs. See [the proof index](PROOFS.md) and
[the Palomar statement package](REGISTRY.md).

Run `lake build +Challenge Solution` with the pinned Lean 4.36.0 toolchain.
`bash check.sh` also prints the axiom audit. The original verified Lean
4.28.0 release remains available [at its pinned commit](https://github.com/nananito-ux/viramelis-i-lean/tree/a6543de00a01186cc802eb146677fb8b9d7d33cb/classification).
The four weighted saddle and stability assertions at repository root are
a separate package; this extension has not yet been registered in Palomar.
