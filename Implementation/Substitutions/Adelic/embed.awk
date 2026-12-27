# Embed only the fixed GP program. Input data are separate integer arrays.
BEGIN { print "static const char *program[] = {" }
{
  sub(/^[[:space:]]+/, ""); sub(/[[:space:]]+$/, "")
  if (!length || /^\\/) next
  if ($0 != "}") {
    multi = multi || /[{]$/
    sub(/[{]$/, "")
    body = body " " $0
    if (multi) next
  }
  gsub(/\\/, "&&", body)
  gsub(/"/, "\\\"", body)
  print "\"" body "\","
  body = ""; multi = 0
}
END { if (multi) exit 1; print "NULL};" }
