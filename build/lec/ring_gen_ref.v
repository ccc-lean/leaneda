module ring_gen_ref (
  input wire clk,
  input wire rst,
  input wire [1-1:0] go
);
  reg [2-1:0] s;
  always @(posedge clk) begin
    if (rst) s <= 2'd0;
    else if (1'b1) s <= w__8;
  end
  wire [1-1:0] w__0;
  assign w__0 = s == 2'd2;
  wire [2-1:0] w__1;
  assign w__1 = go ? 2'd0 : 2'd2;
  wire [1-1:0] w__2;
  assign w__2 = s == 2'd1;
  wire [2-1:0] w__3;
  assign w__3 = go ? 2'd2 : 2'd1;
  wire [1-1:0] w__4;
  assign w__4 = s == 2'd0;
  wire [2-1:0] w__5;
  assign w__5 = go ? 2'd1 : 2'd0;
  wire [2-1:0] w__6;
  assign w__6 = w__4 ? w__5 : s;
  wire [2-1:0] w__7;
  assign w__7 = w__2 ? w__3 : w__6;
  wire [2-1:0] w__8;
  assign w__8 = w__0 ? w__1 : w__7;
endmodule
