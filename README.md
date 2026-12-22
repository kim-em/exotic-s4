# exotic-s4

## Lean toolchain

This project depends on [Tau Ceti](https://github.com/TauCetiProject/TauCeti) at its toolchain
tags (`vX`, currently `v4.38.0-rc2`), and uses Tau Ceti's Lean toolchain and the Mathlib revision
in Tau Ceti's manifest. It moves to each new Tau Ceti toolchain tag, release candidates included.
These bumps are kept current by an AI agent; see
[kim-em/toolchain-bumps](https://github.com/kim-em/toolchain-bumps).

## Standard differential topology admissions

A narrowly scoped textbook fact used by the geometric proofs may be admitted as an explicit `theorem ... := by sorry` under `ExoticS4.External.DiffTop` in `ExoticS4/External/DiffTop*.lean`. Each admission names its Lean consumers, the paper lines and an exact numbered reference, and is listed as “standard, to be discharged” in [the admissions ledger](blueprint/admissions.md#standard-differential-topology-admissions). Submit these admissions for review in a separate PR before using them in a consumer. The papers’ constructions, gluing and excision arguments, framing and placement comparisons, and sign calculations remain proof obligations.

## GitHub configuration

To set up your new GitHub repository, follow these steps:

* Under your repository name, click **Settings**.
* In the **Actions** section of the sidebar, click "General".
* Check the box **Allow GitHub Actions to create and approve pull requests**.
* Click the **Pages** section of the settings sidebar.
* In the **Source** dropdown menu, select "GitHub Actions".

After following the steps above, you can remove this section from the README file.
