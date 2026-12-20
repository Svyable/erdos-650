// Partition one existing logical donor shard into resumable checkpoints.
// Usage: node plan-checkpoints.mjs modules.txt DONOR SHARD SHARDS MAX_MODULES
// Pure planning only. Does not run Lean, create receipts, or launch CI.
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

function plan(contents, donor, shard, shards, maxModules, identity) {
  if (!/^P\d+(?:_\d+){3}$/.test(donor) ||
      ![shard, shards, maxModules].every(Number.isSafeInteger) ||
      shard < 0 || shards < 1 || shard >= shards || maxModules < 1)
    throw new Error("invalid donor, shard or batch size");
  const modules = contents.split(/\r?\n/).filter(s => /\/(?:Q[0-9]+|Root)$/.test(s));
  if (!modules.length || modules.some(s => !s.startsWith(donor + "/") ||
      !/^(?:Q[0-9]+|Root)$/.test(s.slice(donor.length + 1))) ||
      new Set(modules).size !== modules.length)
    throw new Error("empty, duplicate or foreign donor module list");
  const required = modules.filter((_, i) => i % shards === shard);
  if (!required.length) throw new Error("empty logical shard");
  const pieces = [];
  for (let i = 0; i < required.length; i += maxModules)
    pieces.push({ index: pieces.length, modules: required.slice(i, i + maxModules) });
  return { schema: 1, identity, donor, shard, shards, required, pieces };
}

const [path, donor, rawShard, rawShards, rawLimit] = process.argv.slice(2);
const nums = [rawShard, rawShards, rawLimit];
if (!path || process.argv.length !== 7 || !nums.every(s => /^(0|[1-9]\d*)$/.test(s ?? "")))
  throw new Error("usage: node plan-checkpoints.mjs modules.txt DONOR SHARD SHARDS MAX_MODULES");
const bytes = readFileSync(path);
const digest = createHash("sha256").update(bytes).digest("hex");
console.log(JSON.stringify(plan(bytes.toString("utf8"), donor, ...nums.map(Number), digest), null, 2));
