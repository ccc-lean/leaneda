module shiftreg2_ref (
  input wire clk,
  input wire rst,
  input wire [8-1:0] d,
  output wire [8-1:0] out
);
  reg [8-1:0] r0;
  always @(posedge clk) begin
    if (rst) r0 <= 8'd0;
    else if (1'b1) r0 <= d;
  end
  reg [8-1:0] r1;
  always @(posedge clk) begin
    if (rst) r1 <= 8'd0;
    else if (1'b1) r1 <= r0;
  end
  assign out = r1;
endmodule
