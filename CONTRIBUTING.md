# Contributing to Formalized Papers

We intend to submit every eligible contribution to Google DeepMind Formal
Papers. Prepare your work for that destination from the start.

The project is dual-licensed under [MIT](LICENSE-MIT) and
[Apache-2.0](LICENSE-APACHE). By submitting original work, you offer it
under both licenses so each recipient can choose either one
(`MIT OR Apache-2.0`). You retain your copyright. See the [license scope](LICENSE).

There is no project CLA. DCO sign-off applies to commits submitted after
adoption. Existing submissions need no history rewrite.

## Sign off each commit

Read the [Developer Certificate of Origin 1.1](https://developercertificate.org/).
Sign only if you can make that certification, including your right to submit
the work and the public, permanent record of your contribution and identity.
Use your own name and email. Never sign for someone else.

With [Git](https://git-scm.com/docs/git-commit#Documentation/git-commit.txt---signoff),
check your configured identity and run `git commit -s`. For your own latest
unpublished commit, `git commit --amend --no-edit -s` adds a missing trailer.

With [jj](https://docs.jj-vcs.dev/latest/cli-reference/#jj-describe), run
`jj describe` for the current change or `jj describe -r REV` for another
change you own. End the description with a blank line and this trailer,
replacing the example identity with yours.

```text
Explain the change

Signed-off-by: Your Name <you@example.org>
```

Check the exported message with `git log -1 --format=%B REV` using the Git
commit ID. A cryptographic signature alone does not add the DCO trailer.
Preserve authorship, attribution and all valid trailers when carrying patches
forward. Coordinate before rewriting published history.

## Sources and reviews

Cite the precise paper version and location. Distinguish the paper's license
from the artifact's and from your implementation's. For copied or adapted
material, verify the right to redistribute and modify it, keep required
licenses, attribution and NOTICE text, and mark changed files. Record the
source and scope in [PROVENANCE.md](PROVENANCE.md) or a linked tracked
package record. If rights are unclear, leave the material out pending clarification.

Findings, questions and mathematical feedback need no sign-off or permission
statement. If you want maintainers to reuse code from an issue or review,
explicitly opt in, for example by posting the following with the snippet.

> I have the right to contribute the code in [identify snippets or links].
> I offer it under both MIT and Apache-2.0, at the recipient's choice
> (MIT OR Apache-2.0), including adaptation, redistribution and submission
> to Google DeepMind Formal Papers.

Identify any borrowed parts separately. A standing opt-in should specify the
repository, author, dates and exactly which marked snippets it covers. Record
its permalink for each use. Silence, public visibility and permission for a
different review do not count. The person committing the adaptation signs
their own commit. A comment grant and a commit sign-off serve separate purposes.

## Before merge

Copy [the checklist](PR_CHECKLIST.md) into the review on any forge. Reviewers
should inspect the actual proposed commits, including after revisions. Fetch
the current target and proposed head, then use their Git IDs for BASE and HEAD.

```sh
git log --reverse --format='%h %an <%ae>%n%B' BASE..HEAD
```

Check each sign-off against who submitted the change, follow the provenance
links and resolve missing rights or trailers with the contributor before merge.
Repeat on the final commit set if squashing or rebasing changes it. This is
manual review and requires no forge app or CI service.

[Tangled imports](https://tangled.org/docs/guides/importing/) Git history,
branches and tags but leaves issues and pull requests behind. Keep GitHub as
the legacy discussion archive and keep the actual provenance record in Git.
The same checklist works with or without [Spindle workflows](https://tangled.org/docs/spindles/workflows/).

## Preparing for Google DeepMind Formal Papers

Follow [Formal Papers' current contribution instructions](https://github.com/google-deepmind/formal-papers/blob/main/CONTRIBUTING.md),
using the appropriate period repository for paper packages and the main
Formal Papers repository for PaperLib changes. Recurring
contributors should [check or sign the applicable Google CLA](https://cla.developers.google.com/)
early, including employer coverage where relevant. Google requires CLA
coverage for contributions to its project. Local DCO sign-off and
snippet permission do not satisfy Google's CLA process.

Keep the original authors and credits visible. Under section 7 of the
[Google individual CLA](https://cla.developers.google.com/about/google-individual),
submit another person's work separately from your own, identify its complete
source, license and restrictions, and conspicuously label it
“Submitted on behalf of a third-party: [name]”. Check the applicable agreement
and resolve any uncertainty with upstream before submission. Do not represent
a third party's work as your own or assume your CLA covers its author.
