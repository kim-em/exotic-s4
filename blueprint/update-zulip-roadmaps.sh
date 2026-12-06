#!/usr/bin/env bash
# Regenerate Kim's Zulip message listing the roadmap PRs from roadmap-prs.tsv.
set -euo pipefail
cd "$(dirname "$0")"
CREDS=~/metacortex/.credentials/zulip.json
SITE=$(jq -r .sites.leanprover.site $CREDS); EMAIL=$(jq -r .sites.leanprover.email $CREDS); KEY=$(jq -r .sites.leanprover.api_key $CREDS)
{
cat <<'HEAD'
I'm starting to make a whole lot of Tau Ceti roadmaps for the "basic ingredients" of the proof. These are long-winded AI artefacts, but if anyone wants to criticize them, or interview an AI about them an report you collective criticisms, that might be helpful.

HEAD
while IFS=$'\t' read -r n desc; do echo "* TauCetiRoadmap#$n ($desc)"; done < roadmap-prs.tsv
} > /tmp/zulip-roadmaps.md
cat /tmp/zulip-roadmaps.md
[ "${1:-}" = "--send" ] && curl -sSX PATCH "$SITE/api/v1/messages/646932276" -u "$EMAIL:$KEY" --data-urlencode "content@/tmp/zulip-roadmaps.md" | jq -c .
